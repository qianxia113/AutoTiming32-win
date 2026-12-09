/*
 * Auto Timing 32（自动切换显示模式 · 32 位）— 扩展版
 *
 * 本版在原有「EDID 过滤 + 自动循环切换」基础上新增：
 *   1) EDID 一致性检查：逐块累加和(校验和)校验、扩展块数量与实到块数对比、
 *      首选项/必要时序是否缺失、系统模式与 EDID 声明的互相覆盖情况；
 *   2) 多种循环策略：顺序 / 随机打乱 / 往返(ping-pong) / 极限高刷重点轰炸，
 *      并统计每组 timing 被切到的次数（覆盖率，确保没有遗漏）；
 *   3) 全屏测试画面跟随：每切一组 timing 自动全屏显示 纯色(红绿蓝白黑) /
 *      灰阶 / 棋盘格 / 综合循环，边切边看花屏、闪屏、拖影；
 *   4) 界面重排：选项卡式布局 + 现代主题控件；窗口固定 600×396 客户区
 *      （含标题栏与边框不超过 640×480），任何分辨率/DPI 变化都不会被拉伸。
 */
#define WINVER 0x0601
#define _WIN32_WINNT 0x0601
#define WIN32_LEAN_AND_MEAN
#ifndef UNICODE
#define UNICODE
#endif
#ifndef _UNICODE
#define _UNICODE
#endif
#include <windows.h>
#include <commctrl.h>
#include <setupapi.h>
#include <dbt.h>          /* WM_DEVICECHANGE 的 DBT_* 常量（热插拔自动重读） */
#include <objbase.h>
#include <initguid.h>
#include <wbemidl.h>
#include <tchar.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <math.h>
#include <shellapi.h>
/* OPM（HDCP 查询）需要；d3d9.h 必须先于 opmapi.h */
#include <d3d9.h>
#include <opmapi.h>

/* 异步执行“重新读取 EDID”：先让按钮禁用态绘制生效，再开始读取，防止连点反复刷新 */
#define WM_DOREFRESH (WM_USER + 101)

/* 统一格式化：MinGW / MSVC 都可用，且保证一定以 0 结尾（_snwprintf 截断时不写 0） */
#define XSNPRINTF(buf, cch, ...)                                    \
    do {                                                            \
        _snwprintf((buf), (size_t)(cch), __VA_ARGS__);               \
        (buf)[(size_t)(cch) - 1] = 0;                                \
    } while (0)

/* ---------- 窗口尺寸约束 ----------
   客户区固定 600×396（100% 缩放），加上标题栏/边框约 616×435，
   严守“整窗不超过 640×480”；由此推出实际布局缩放只能是 100%，
   于是任何分辨率/DPI 变化下窗口尺寸都完全不变，不会被拉伸。 */
/* ================= 轻量主题（保持系统原生风格，只做配色/间距打磨） =================
   历史教训（v7.9.1）：v8.x 的全自绘界面（圆角按钮、自绘页签、自绘列表）
   虽然好看，但引入了大量显示问题，最后整块回退。
   本版只做“不接管绘制”的打磨：
     · 统一浅色背景 + 静态文本透明（不再出现灰底方框）
     · 列表去掉网格线、加斑马纹与当前行高亮（仅 NM_CUSTOMDRAW 改颜色，不接管绘制）
     · 主按钮加粗 + 默认按钮边框，页签加宽内边距
     · 状态区加分隔线、行高按字体实测
   这样既提升观感，又不会重蹈“自绘导致错位/闪烁”的覆辙。 */

#define UI_BG        RGB(246, 246, 248)   /* 窗口底色 */
#define UI_BG_STRIP  RGB(250, 250, 252)   /* 状态区底色 */
#define UI_LINE      RGB(226, 226, 231)   /* 分隔线 */
#define UI_TEXT      RGB(28, 28, 30)      /* 正文 */
#define UI_TEXT_DIM  RGB(120, 120, 128)   /* 次级文字 */
#define UI_ROW_ALT   RGB(246, 246, 250)   /* 斑马纹（比白底深一档，肉眼可辨又不抢内容） */
#define UI_ROW_CUR   RGB(233, 242, 255)   /* 当前模式行 */

static HFONT g_uiFont;        /* 界面字体（前向声明，列表自绘要用） */
static HFONT g_uiFontBold;    /* 界面粗体（表头 / 主按钮） */
static BOOL  g_edidFilter, g_multiAll, g_freezeCounters;   /* 前向声明：列表自绘要用 */

/* 窗口/标签/输入框的背景刷子：只在启动时建一次，退出时销毁。
   以前用系统 COLOR_BTNFACE（240 灰），换成浅色底后必须同时接管
   WM_CTLCOLORSTATIC，否则每个 Static 标签周围都会留下一块灰方框。 */
static HBRUSH g_bgBrush = NULL;
static HBRUSH g_editBrush = NULL;

/* 列表当前行缓存：mode_is_current() 内部要 EnumDisplaySettings，
   每画一行调一次太浪费；300ms 内复用同一个结果。 */
static int   g_curIdx = -1;
static DWORD g_curIdxTick = 0;

/* 画一条 1px 水平分隔线（状态区上方、页签下方都用它） */
static void th_hline(HDC dc, int x1, int x2, int y, COLORREF col)
{
    RECT r;
    HBRUSH b;
    if (x2 <= x1) return;
    r.left = x1; r.right = x2; r.top = y; r.bottom = y + 1;
    b = CreateSolidBrush(col);
    FillRect(dc, &r, b);
    DeleteObject(b);
}


#define CLI_W        600
#define CLI_H        396
#define WIN_LIMIT_W  640
#define WIN_LIMIT_H  480
#define WIN_STYLE    (WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX | WS_CLIPCHILDREN \
                      | WS_THICKFRAME | WS_MAXIMIZEBOX)

/* ONLY place to change the title version (keep app.rc FILEVERSION in sync) */
#define APP_VERSION_STR _T("7.12.2")
#define APP_TITLE       _T("自动切换显示器模式 32 位 v") APP_VERSION_STR

/* ---------- 模式数据结构 ---------- */
/* ================================================================ */

typedef struct {
    DWORD w, h, freq;
    BOOL  interlaced;
    BOOL  nearDup;      /* 与另一个时序只差 1Hz（59/60、119/120）：列表里标注出来 */
    int   fmt;          /* 恒为 -1：保留字段（曾用于「位深展开」，该功能已移除） */
} Mode;

#define MAX_MODES 512
static Mode g_all[MAX_MODES];   static int g_allCount = 0;
static Mode g_modes[MAX_MODES]; static int g_nmodes = 0;

/* ---------- 控件句柄 ---------- */
static HWND g_list, g_edit, g_combo, g_tab,
            g_btnLoop, g_btnBreak, g_btnRefresh, g_btnAll,
            g_btnSelHi, g_btnReset, g_cmbStrat, g_cmbPat,
            g_repEdit, g_btnRecheck, g_btnExpRep, g_btnExpEdid, g_helpEdit,
            g_btnBase, g_btnDiff, g_btnExpHtml, g_btnExpLog;

/* 底部三行状态不再用 STATIC 子控件，直接在主窗口 WM_PAINT 里画：
   子控件每次改文字都是“擦背景 + 画字”两次可见动作，切模式时这一行就会闪；
   父窗口一次画完则是一帧原子更新，不会再有闪烁。 */
#define STATUS_LINES   3
#define STATUS_CCH     384
static TCHAR g_statusText[STATUS_LINES][STATUS_CCH];
static HWND  g_mainWnd = NULL;   /* main window (status invalidation) */

static BOOL g_looping = FALSE;
static int  g_loopOrder[MAX_MODES], g_loopCount = 0, g_loopIdx = 0, g_timerSec = 7;

/* 循环统计：完整循环次数、累计切换次数、开始时刻、停止时冻结的用时(秒) */
static DWORD g_statCycles = 0, g_statSwitches = 0, g_statFail = 0;
static DWORD g_statStartTick = 0, g_statElapsed = 0;

static DWORD g_origW, g_origH, g_origFreq, g_origBpp;
static DWORD g_lastW, g_lastH, g_lastF;   /* 循环中最后一次实际应用的模式 */
static BOOL  g_hasLast = FALSE;
static BOOL  g_hasOrig = FALSE;

/* ---------- EDID 数据结构 ---------- */
typedef struct { DWORD w, h, freq; char src; } EdidMode;
static EdidMode g_edid[MAX_MODES];
static int      g_edidCount = 0;
static TCHAR    g_monitorName[256] = _T("");
static BOOL     g_edidOk = FALSE;
static BOOL     g_edidEmpty = FALSE;
static TCHAR    g_edidDiag[160] = _T("");
static BOOL     g_pendingWarn = FALSE;

/* 当前选中显示器的原始 EDID（供“导出 EDID”与一致性检查） */
static BYTE  g_rawEdid[1024];
static DWORD g_rawLen = 0;
static BOOL  g_quietExport = FALSE;   /* TRUE=导出时不弹提示框（报告打包时用） */

/* 勾选状态记忆（按 分辨率×刷新率），切换过滤/重读时保留 */
typedef struct { DWORD w, h, f; int fmt; BOOL checked; } SelRec;
static SelRec g_sel[MAX_MODES];
static int    g_selN = 0;

/* 前向声明：这几个函数在文件后部定义，但前面（日志导出/开始循环）要用 */
static void config_dir(TCHAR *out, int cch);
static void settings_path(TCHAR *out, int cch);
static void pending_restore_write(DWORD w, DWORD h, DWORD f, DWORD bpp);
static void pending_restore_clear(void);
static void pending_restore_check(HWND hwnd);
static void link_invalidate(void);
static void apply_log_add(int listIdx, int res);
static const TCHAR *cds_reason(LONG r);

/* ==================================================================== */
/*  显示器“枚举实例”解析                                                  */
/*                                                                       */
/*  EnumDisplayDevices 给的 DeviceID 是类式路径                          */
/*  MONITOR\MFG\{类GUID}\000n，它在 HKLM\...\Enum\ 下并不存在；       */
/*  而注册表 EDID 在 DISPLAY\MFG\5&..&UIDn\Device Parameters\EDID。     */
/*  这里把所选显示器映射到真正的枚举实例，直读与实例匹配才有意义。        */
/* ==================================================================== */

/* 取某个 \.\DISPLAYn 的显示器设备路径 + 链路标识（一次 QueryDisplayConfig） */
static BOOL qdc_target(const char *dev, WCHAR *monPath, int pathcch,
                       WCHAR *friendly, int fcc, WORD *mfg, WORD *prod)
{
    WCHAR devW[32] = { 0 };
    DWORD flagsArr[2];
    int fi;

    if (monPath && pathcch > 0) monPath[0] = 0;
    if (friendly && fcc > 0) friendly[0] = 0;
    if (mfg) *mfg = 0;
    if (prod) *prod = 0;
    if (dev) MultiByteToWideChar(CP_ACP, 0, dev, -1, devW, 32);

    flagsArr[0] = QDC_ONLY_ACTIVE_PATHS;
    flagsArr[1] = QDC_ONLY_ACTIVE_PATHS | QDC_VIRTUAL_MODE_AWARE;
    for (fi = 0; fi < 2; fi++) {
        UINT32 np = 0, nm = 0, i;
        DISPLAYCONFIG_PATH_INFO *paths;
        DISPLAYCONFIG_MODE_INFO *modes;
        if (GetDisplayConfigBufferSizes(flagsArr[fi], &np, &nm) != 0) continue;
        paths = (DISPLAYCONFIG_PATH_INFO *)calloc(np, sizeof(*paths));
        modes = (DISPLAYCONFIG_MODE_INFO *)calloc(nm, sizeof(*modes));
        if (paths && modes && QueryDisplayConfig(flagsArr[fi], &np, paths, &nm, modes, NULL) == 0) {
            for (i = 0; i < np; i++) {
                DISPLAYCONFIG_PATH_INFO *p = &paths[i];
                DISPLAYCONFIG_SOURCE_DEVICE_NAME sn;
                DISPLAYCONFIG_TARGET_DEVICE_NAME tn;
                if (!(p->flags & DISPLAYCONFIG_PATH_ACTIVE)) continue;
                ZeroMemory(&sn, sizeof(sn));
                sn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_SOURCE_NAME;
                sn.header.size = sizeof(sn);
                sn.header.adapterId = p->sourceInfo.adapterId;
                sn.header.id = p->sourceInfo.id;
                if (DisplayConfigGetDeviceInfo(&sn.header) != 0) continue;
                if (devW[0] && _wcsicmp(sn.viewGdiDeviceName, devW) != 0) continue;
                ZeroMemory(&tn, sizeof(tn));
                tn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_TARGET_NAME;
                tn.header.size = sizeof(tn);
                tn.header.adapterId = p->targetInfo.adapterId;
                tn.header.id = p->targetInfo.id;
                if (DisplayConfigGetDeviceInfo(&tn.header) != 0) continue;
                if (monPath && pathcch > 0 && tn.monitorDevicePath[0])
                    wcsncpy(monPath, tn.monitorDevicePath, (size_t)pathcch - 1);
                if (friendly && fcc > 0 && tn.monitorFriendlyDeviceName[0])
                    wcsncpy(friendly, tn.monitorFriendlyDeviceName, (size_t)fcc - 1);
                if (mfg && prod && tn.flags.edidIdsValid) {
                    *mfg = tn.edidManufactureId;
                    *prod = tn.edidProductCodeId;
                }
                free(paths); free(modes);
                return (monPath && pathcch > 0) ? (monPath[0] != 0) : TRUE;
            }
        }
        free(paths); free(modes);
    }
    return FALSE;
}

/* \\?\DISPLAY#HKC3270#5&2824990e&0&UID4355#{GUID} => DISPLAY\HKC3270\5&2824990e&0&UID4355 */
static void monpath_to_inst(const WCHAR *p, char *out, size_t cap)
{
    char buf[400];
    int n, seg = 0;
    size_t o = 0;
    out[0] = 0;
    if (!p || !p[0]) return;
    if (WideCharToMultiByte(CP_ACP, 0, p, -1, buf, sizeof(buf), NULL, NULL) <= 0) return;
    n = (int)strlen(buf);
    if (n > 4 && buf[0] == '\\' && buf[1] == '\\' && buf[2] == '?' && buf[3] == '\\')
        memmove(buf, buf + 4, (size_t)n - 3);
    for (n = 0; buf[n] && o + 1 < cap; n++) {
        if (buf[n] == '#') {
            seg++;
            if (seg >= 3) break;
            buf[n] = '\\';
        }
        out[o++] = buf[n];
    }
    out[o] = 0;
}

/* 退路：类式 DeviceID 末段（0001）对应 Enum 实例的 Driver 值末段 */
static BOOL inst_by_class_index(const char *deviceKey, const char *deviceId,
                                char *out, size_t cap)
{
    char idx[32] = "", vendor[64] = "";
    const char *p;
    HKEY hRoot = NULL, hAd = NULL;
    int adIdx, inIdx;
    BOOL ok = FALSE;
    size_t n;
    DWORD type = 0, vlen;

    out[0] = 0;
    p = deviceId ? strrchr(deviceId, '\\') : NULL;
    if (p && p[1]) { strncpy(idx, p + 1, sizeof(idx) - 1); idx[sizeof(idx) - 1] = 0; }
    if (!idx[0]) {
        p = deviceKey ? strrchr(deviceKey, '\\') : NULL;
        if (p && p[1]) { strncpy(idx, p + 1, sizeof(idx) - 1); idx[sizeof(idx) - 1] = 0; }
    }
    if (!idx[0]) return FALSE;
    if (deviceId) {
        const char *b = strchr(deviceId, '\\');
        if (b && b[1]) {
            const char *e = strchr(b + 1, '\\');
            n = e ? (size_t)(e - (b + 1)) : strlen(b + 1);
            if (n > sizeof(vendor) - 1) n = sizeof(vendor) - 1;
            memcpy(vendor, b + 1, n); vendor[n] = 0;
        }
    }
    if (!vendor[0]) return FALSE;

    if (RegOpenKeyExA(HKEY_LOCAL_MACHINE,
            "SYSTEM\\CurrentControlSet\\Enum\\DISPLAY", 0, KEY_READ, &hRoot) != ERROR_SUCCESS)
        return FALSE;
    for (adIdx = 0; !ok; adIdx++) {
        char adName[128]; DWORD adLen = sizeof(adName);
        if (RegEnumKeyExA(hRoot, adIdx, adName, &adLen, NULL, NULL, NULL, NULL) != ERROR_SUCCESS)
            break;
        if (_stricmp(adName, vendor) != 0) continue;
        if (RegOpenKeyExA(hRoot, adName, 0, KEY_READ, &hAd) != ERROR_SUCCESS) continue;
        for (inIdx = 0; !ok; inIdx++) {
            char inName[160]; DWORD inLen = sizeof(inName);
            HKEY hIn = NULL;
            char drv[400];
            if (RegEnumKeyExA(hAd, inIdx, inName, &inLen, NULL, NULL, NULL, NULL) != ERROR_SUCCESS)
                break;
            if (RegOpenKeyExA(hAd, inName, 0, KEY_READ, &hIn) != ERROR_SUCCESS) continue;
            vlen = sizeof(drv) - 1; type = 0; drv[0] = 0;
            if (RegQueryValueExA(hIn, "Driver", NULL, &type, (BYTE *)drv, &vlen) == ERROR_SUCCESS
                && type == REG_SZ) {
                char *q = strrchr(drv, '\\');
                if (q && _stricmp(q + 1, idx) == 0) {
                    _snprintf(out, cap, "DISPLAY\\%s\\%s", adName, inName);
                    ok = TRUE;
                }
            }
            RegCloseKey(hIn);
        }
        RegCloseKey(hAd);
    }
    RegCloseKey(hRoot);
    return ok;
}

/* 可选择的显示器（下拉框）：笔记本外接时可指定要读取/操作哪一台 */
typedef struct {
    char  devName[32];   /* \\.\DISPLAYn，用于枚举模式 / 切换 / 活动信号 */
    char  monId[256];    /* 类式 ID：MONITOR\MFG\{类GUID}\000n（Enum\ 下不存在） */
    char  instId[160];   /* 真正的枚举实例：DISPLAY\MFG\5&..&UIDn（EDID 就在这里） */
    TCHAR title[140];    /* 下拉框显示名 */
    BOOL  primary;
} TargetMon;
static TargetMon g_tmon[16];
static int g_tmonN = 0, g_tmonSel = 0;
static BOOL g_refreshing = FALSE;   /* 重新读取进行中：忽略重复/排队点击，防止反复刷新 */

/* ---------- DPI / 布局缩放 ----------
   g_sysDpi：窗口所在显示器的 DPI（用于边框等非客户区）；
   g_dpi   ：实际布局用的 DPI，已按“整窗 ≤640×480 且 ≤工作区”收敛。 */
static UINT  g_sysDpi = 96;
static BOOL  g_patClosedByUser = FALSE;
static BOOL  g_edidSuspect = FALSE;   /* 读到的 EDID 与所选显示器的链路标识不一致 */
static BOOL  g_pendingRebuild = FALSE;  /* 循环中遇到 DPI 变化：先记下，停止后再重建界面 */
static UINT  g_dpi = 96;
static HFONT g_uiFont = NULL;
static HFONT g_monoFont = NULL;

/* 顶部四个 Static 没有句柄变量，整表重排时要一起移动，单独记下来 */
static HWND  g_lblMon, g_lblStrat, g_lblInt, g_lblPat;

/* 窗口“家位置”：长期切分辨率会被挤到工作区边上，大分辨率回来时要能放回去，
   否则窗口越跑越偏、甚至拖不回来 */
static BOOL  g_haveHome = FALSE;
static int   g_homeX = 0, g_homeY = 0;

/* 整表重排的防递归标记 + 上次重排时的客户区/DPI（没变就不做无谓重绘） */
static HWND  g_lblScale, g_cmbScale;   /* 界面缩放 */
static BOOL  g_edidFilter = TRUE;   /* 只列 EDID 声明过的模式（原来那个复选框，现在常开） */
static BOOL  g_settingsDirty = FALSE;   /* 有改动就 2 秒后自动落盘 */
/* 手动双击切换前记录的模式：万一新模式下黑屏/不可用，按 ESC 可以切回来 */
static BOOL  g_manPrevValid = FALSE;
/* 循环中的“暂停/继续”：暂停时不推进模式、用时定格 */
static BOOL  g_inSizeMove = FALSE;   /* 正在拖拽窗口边缘：期间不重建界面 */
static BOOL   g_preLoopFit = FALSE;     /* 循环开始时为适配最小分辨率缩过窗口 */
static RECT   g_preLoopRect;
static UINT   g_preLoopDpi = 0;
static BOOL   g_pseudoMax = FALSE;      /* 用“撑到内容刚好放满”代替系统最大化 */
static RECT   g_preMaxRect;             /* 最大化之前的窗口位置/大小 */
static DWORD  g_lastStepTick = 0;      /* 上一次推进模式的时刻（看门狗用） */
static BOOL   g_paused = FALSE;
static DWORD  g_pauseStart = 0;      /* 本次暂停开始的 tick */
static DWORD  g_pauseAccum = 0;      /* 累计已暂停的毫秒数（从用时里扣掉） */
static char  g_lastMonId[256] = "";   /* 上次选中的显示器实例（settings.ini 里 monitor=） */
static DWORD g_manPrevW = 0, g_manPrevH = 0, g_manPrevF = 0, g_manPrevBpp = 0;
static BOOL  g_needFullRepaint = FALSE; /* 窗口曾被小分辨率裁过：等桌面够大再补一次整窗重绘 */
static BOOL  g_multiAll = FALSE;        /* 所有显示器同时切换 */
/* AMD ADLX 探测默认关闭：它是按硬编码虚表下标直接调 amdadlx32.dll 的，
   不同驱动版本的虚表布局不一致，索引对不上会跳到非法地址 —— 实测在部分 AMD 卡上
   表现为"卡一下然后闪退"。链路实测只是报告里的附加信息，不值得冒崩进程的风险，
   需要时用命令行 --adlx 显式打开。 */
static BOOL  g_adlxOptIn = FALSE;
static HWND  g_chkMulti = NULL;
static HWND  g_chkEdid = NULL;      /* 仅显示 EDID 模式（默认勾选） */
static HWND  g_chkFreezeCnt = NULL;
static HWND  g_btnHdr = NULL;       /* HDR 开/关（色彩位深切换的唯一公开入口） */
static HWND  g_btnPause = NULL;     /* 暂停/继续 */
static HWND  g_btnMax = NULL;       /* 撑满/还原 */
static BOOL  g_freezeCounters = FALSE;

/* 多屏切换时逐台记下原始模式，停止后逐台恢复（不能都按所选那台还原） */
typedef struct { char dev[32]; DWORD w, h, f, bpp; BOOL has; } OrigMode;
static OrigMode g_origMulti[16];
static int      g_origMultiN = 0;
static BOOL  g_inLayout = FALSE;
static int   g_lastCliW = -1, g_lastCliH = -1;
static UINT  g_lastDpi = 0;
static int   g_scalePct = 0;      /* --scale 百分比；0 = 跟随显示器 DPI */

static int PX_AT(int v, UINT dpi) { return MulDiv(v, (int)(dpi ? dpi : 96), 96); }
static int PX(int v) { return PX_AT(v, g_dpi); }

/* ---------- 循环策略 / 覆盖率统计 ---------- */
enum { STRAT_SEQ = 0, STRAT_SHUFFLE, STRAT_PINGPONG, STRAT_BURST };
static int g_strategy = STRAT_SEQ;

/* apply_mode 的返回值：把“切成功 / 本来就是这个模式 / 被拒绝 / 切了但没到位”分开。
   以前只有 TRUE/FALSE，于是“驱动就近匹配（要 144Hz 给 120Hz）”和真正的成功
   在统计里长得一模一样 —— 这正是测试结论不可信的根源。 */
enum { APPLY_OK = 0, APPLY_SKIP, APPLY_REJECT, APPLY_MISMATCH };
static BOOL apply_ok(int res) { return res == APPLY_OK || res == APPLY_SKIP; }

/* apply_mode 把“最后一次切换”的细节写在这里，供 hit_add_result 记账 */
static LONG  g_lastApplyCode = 0;    /* ChangeDisplaySettingsEx 的原始返回码 */
static DWORD g_lastAw = 0, g_lastAh = 0, g_lastAf = 0;   /* 回读到的实际模式 */

/* 每组 timing 被切到的次数（按 分辨率×刷新率×格式 记忆，列表重建/过滤后依然有效） */
typedef struct {
    DWORD w, h, f;
    int   fmt;          /* 与 Mode.fmt 对应：-1=不区分 */
    DWORD hits;         /* 真正发生的切换次数（不含“本来就是这个模式”） */
    DWORD fail;         /* 失败次数 */
    DWORD skip;         /* 本来就停在这个模式、没有真切换的次数 */
    int   tried;        /* 是否试过 */
    int   res;          /* 最后一次的 APPLY_* */
    LONG  code;         /* 最后一次的原始返回码（0=成功/无） */
    DWORD aw, ah, af;   /* 最后一次回读到的实际模式（0=没读到） */
} HitRec;
static HitRec g_hits[MAX_MODES];
static int    g_hitN = 0;

/* 本轮循环涉及的模式集合（按 分辨率×刷新率×格式 记录，列表重建/过滤后仍然有效） */
typedef struct { DWORD w, h, f; int fmt; } CovRec;
static CovRec g_cov[MAX_MODES];
static int    g_covN = 0;

/* 计划序列（值 = g_loopOrder 内的位置），以及策略状态 */
static int g_plan[MAX_MODES * 2];
static int g_planN = 0, g_planPos = 0;
static int g_focus[MAX_MODES], g_focusN = 0;   /* 高刷重点集合 */
static int g_rest[MAX_MODES], g_restN = 0, g_restPos = 0;
static BYTE g_passSeen[MAX_MODES];  /* 本轮循环已覆盖标记（用于“完整循环”计数） */
static int  g_passCount = 0;

/* ---------- 全屏测试画面 ---------- */
enum { PAT_OFF = 0, PAT_SOLID, PAT_GRAY, PAT_CHECKER, PAT_ALL, PAT_CHECKER1, PAT_FINETEX };
static int   g_patMode = PAT_OFF;    /* 下拉框选择（用户偏好） */
static int   g_patStage = 0;           /* 当前序列内的第几张 */
static BOOL  g_patVisible = FALSE;
static HWND  g_testWnd = NULL;
static DWORD g_hintUntil = 0;          /* 提示条显示到该时刻（GetTickCount） */
static TCHAR g_testInfo[300] = _T("");
static HBRUSH g_brCheck[4] = {0};
static HBRUSH g_brCheck1 = NULL;      /* 1 像素棋盘（DSC 伪影测试图） */
static HBITMAP g_gradBm = NULL;
static HDC     g_gradDc = NULL;

/* ---------- EDID 校验（结构 / 一致性规则库） ---------- */
enum { SEV_INFO = 0, SEV_WARN = 1, SEV_ERR = 2 };
#define MAX_FIND 160

typedef struct {
    TCHAR code[16];
    int   sev;
    TCHAR msg[340];
    TCHAR where[80];
    TCHAR hint[300];
} Finding;

typedef struct {
    int    pclkHz;
    DWORD  ha, hb, va, vb, htot, vtot, hmm, vmm;
    int    interlaced;
    double hz, hkhz;
    TCHAR  name[52];
} DtdT;

/* 每个扩展块的摘要（报告与基线对比都要用） */
typedef struct {
    int   idx;
    BYTE  tag;
    int   dbN;        /* CTA 数据块个数 */
    int   vicN;       /* CTA VIC 个数 */
    int   dtdN;       /* 块内 DTD 个数 */
    int   nativeDecl; /* CTA 声明的原生 DTD 个数 */
    int   sect;       /* DisplayID 子块个数 */
    int   timed;      /* DisplayID 详细时序个数 */
    BOOL  audio;
} ExtInfo;

typedef struct {
    /* ---- 基本块 ---- */
    BOOL  headerOk, csumOk, mfgValid, digital, prefTiming, srgb, contFreq;
    BOOL  standby, suspend, activeOff;
    WORD  mfgRaw, prod;
    DWORD serial;
    int   week, year, version, revision;
    TCHAR mfg[8];
    int   ifCode, depthCode, colorType;
    int   sizeH, sizeV, gamma100, features, extCount, blocks, aspectMode;
    double diagInch, aspect;
    TCHAR name[80], serialStr[80];
    int   estN, estMfg, stdN, stdInvalid;
    int   descDtd, descName, descSerial, descRange, descAscii, descDummy, descInvalid, descOther;
    int   firstDescDtd;
    BOOL  rangeOk;
    int   vmin, vmax, hmin, hmax, maxpclk, rangeFlags;
    /* ---- DTD ---- */
    DtdT  dtd[96];
    int   dtdN;
    /* ---- CTA 汇总 ---- */
    BOOL  hasCta;
    int   ctaCount, ctaRev;
    int   svdN, svdDup, svdVic0, svdUnknown;
    int   vicList[96], vicN;
    int   nativeDtdDecl, ctadtdN;
    BOOL  ctaBasicAudio, ctaHasAudio;
    BOOL  hasFreeSync, hasHdmiF, hasHdmi14, hasHdr, hasDsc;
    int   vrrMin, vrrMax, maxFrl, maxTmds;
    /* ---- DisplayID ---- */
    BOOL  hasDid;
    int   didCount, didVer, didSections, didTimings;
    /* ---- 扩展块 ---- */
    ExtInfo ext[16];
    int   extN;
    int   extTag[256];
    int   unknownExt, extBadCsum;
    /* ---- 厂商块 / HDR / 色域 / 主机侧状态 ---- */
    int   fsVMin, fsVMax, fsBlk;        /* AMD FreeSync 8 位字段（payload[5]/[6]，单字节封顶） */
    int   amdTailByte, amdTailLe16;     /* AMD 私有区：payload[13] 单字节 / payload[13..14] 16 位小端 */
    BOOL  hasAmdTail;
    int   vrrEffMin, vrrEffMax;         /* 有效 VRR 区间：合并各来源最宽值 */
    double topHz;                      /* 最高已声明时序的刷新率（含 DisplayID） */
    int   didUnparsed;                  /* DisplayID 中未解析的时序子块数 */
    int   didType1;                     /* DisplayID Type I 时序条数（规则 071 用） */
    int   vicUnknown;                   /* 未内置名称的 VIC 处数（EDID-034） */
    BYTE  fsRaw[32]; int fsRawLen;
    int   hdrEotf, hdrStaticMeta, hdrBlk, hdrPresent;
    int   hdrMaxLumCode, hdrMinLumCode, hdrMaxFALLCode;
    double hdrMaxLum, hdrMinLum, hdrMaxFALL;
    double rx, ry, gx, gy, bx, by, wx, wy, gamutArea;
    double gamutVol[4], gamutCov[4];    /* sRGB / DCI-P3 / AdobeRGB / BT.2020 */
    int   ppi;
    BOOL  acValid, acSupported, acEnabled, acWide;
    int   acEnc;                        /* 0=RGB 1=YCbCr444 2=YCbCr422 3=YCbCr420 */
    int   acMode;                       /* INFO_2 activeColorMode：0=SDR 1=ACM 2=HDR，-1=未知 */
    int   acBits;
    BOOL  sdrWhiteValid; int sdrWhite;
    BOOL  opmValid; long opmHr;
    int   opmMethod;                    /* 1=按目标(LUID+targetId) 2=按 HMONITOR 0=都失败 */
    long  opmHr2;                       /* 第一条路径的 HRESULT（失败诊断用） */
    BOOL  nvHdcpOk;                     /* NVIDIA GPU 侧 HDCP 状态是否取到 */
    int   nvHdcpFuse, nvHdcpKeySrc, nvHdcpKeyState;    int   opmConnector; unsigned opmProtMask; int opmHdcpLevel, opmHwProt;
    /* ---- 与系统 / 主机交叉核对 ---- */
    int   sysUndeclared, edidUnprovided, selUndeclared, selTotal;
    BOOL  has640, prefInSys, prefResInSys;
    BOOL  gpuValid;
    WORD  gpuMfg, gpuProd;
    TCHAR gpuName[80];
    /* ---- 结论统计 ---- */
    int   nErr, nWarn, nInfo;
} EdidParsed;

static EdidParsed g_ep;
/* 非空 = 报告来自这个 EDID 文件（提前声明：fmt_refresh_from_dc 要用它判断
   是否可以把链路实时状态写回 g_ep —— 文件模式下绝不能写） */
static TCHAR      g_edidFile[MAX_PATH] = _T("");

/* 开关“高级颜色/HDR”：Windows 公开接口里唯一能改变链路位深的开关 */
static HRESULT set_advanced_color_state_ex(BOOL on)
{
    DISPLAYCONFIG_SET_ADVANCED_COLOR_STATE st;
    UINT32 np = 0, nm = 0, i;
    DISPLAYCONFIG_PATH_INFO *paths;
    DISPLAYCONFIG_MODE_INFO *modes;
    HRESULT hr = E_FAIL;
    const UINT32 flags = QDC_ONLY_ACTIVE_PATHS;

    if (GetDisplayConfigBufferSizes(flags, &np, &nm) != 0) return hr;
    paths = (DISPLAYCONFIG_PATH_INFO *)calloc(np, sizeof(*paths));
    modes = (DISPLAYCONFIG_MODE_INFO *)calloc(nm, sizeof(*modes));
    if (!paths || !modes || QueryDisplayConfig(flags, &np, paths, &nm, modes, NULL) != 0) {
        free(paths); free(modes);
        return hr;
    }
    for (i = 0; i < np; i++) {
        if (!(paths[i].flags & DISPLAYCONFIG_PATH_ACTIVE)) continue;
        ZeroMemory(&st, sizeof(st));
        st.header.type = DISPLAYCONFIG_DEVICE_INFO_SET_ADVANCED_COLOR_STATE;
        st.header.size = sizeof(st);
        st.header.adapterId = paths[i].targetInfo.adapterId;
        st.header.id = paths[i].targetInfo.id;
        st.enableAdvancedColor = on ? 1u : 0u;
        hr = DisplayConfigSetDeviceInfo(&st.header);
        break;
    }
    free(paths); free(modes);
    return hr;
}

/* ==================== 色彩格式（A 读 / C 切） ==================== */
/* 变体编号：0=8bit RGB 1=10bit RGB 2=8bit YCbCr444 3=10bit YCbCr444
             4=8bit YCbCr422 5=10bit YCbCr422 */
#define FMT_N 6

/* 循环开始前的原始模式：随 settings.ini 一起存（restore= 行）。
   进程被强杀/崩溃时这行还在，下次启动就能问一句要不要恢复。
   —— 不能用“写独立文件”的方案：settings_save 会整文件重写，会把标记冲掉。 */
static BOOL  g_restorePending = FALSE;
static DWORD g_restoreW = 0, g_restoreH = 0, g_restoreF = 0, g_restoreBpp = 32;
static int  g_fmtEnc = -1;           /* 当前链路编码：0=RGB 1=444 2=422 3=420 -1=未知 */
static int  g_fmtBpc = 0;            /* 当前链路每通道位深 */
static int  g_fmtHdr = -1;           /* 当前是否高级颜色/HDR */
static BOOL g_edid444 = FALSE, g_edid422 = FALSE;   /* EDID/CTA 声明支持 */

/* ---- 真正的“HDR 开没开” ----
   只用 GET_ADVANCED_COLOR_INFO 的 advancedColorEnabled 判断是不准的：
   Win11 打开“自动颜色管理(ACM)”后，SDR 桌面也会报 advancedColorEnabled=1，
   于是“10bit + ACM”会被误标成 HDR —— 正是用户反馈的
   “只要 10bit 就显示 HDR，可我没开 HDR”。
   GET_ADVANCED_COLOR_INFO_2（type=15，Win11 22000+）多给一个
   activeColorMode：0=SDR 1=WCG(ACM) 2=HDR。用它才分得清。 */
#ifndef DISPLAYCONFIG_DEVICE_INFO_GET_ADVANCED_COLOR_INFO_2
#define DISPLAYCONFIG_DEVICE_INFO_GET_ADVANCED_COLOR_INFO_2 15
#endif
typedef struct {
    DISPLAYCONFIG_DEVICE_INFO_HEADER header;
    UINT32 value;                 /* 位域：supported/enabled/wide/forceDisabled/... */
    UINT32 colorEncoding;
    UINT32 bitsPerColorChannel;
    UINT32 activeColorMode;       /* 0=SDR 1=WCH(ACM) 2=HDR */
} ACI2_T;
#define AC2_SDR  0
#define AC2_WCG  1
#define AC2_HDR  2

static int fmt_bpc(int fmt)      { return (fmt & 1) ? 10 : 8; }
static int fmt_enc(int fmt)      { return (fmt <= 1) ? 0 : (fmt <= 3 ? 1 : 2); }
static const TCHAR *fmt_name(int fmt)
{
    static const TCHAR *n[FMT_N] = {
        _T("8bit RGB"), _T("10bit RGB"),
        _T("8bit YCbCr444"), _T("10bit YCbCr444"),
        _T("8bit YCbCr422"), _T("10bit YCbCr422")
    };
    if (fmt < 0 || fmt >= FMT_N) return _T("");
    return n[fmt];
}

/* 轻量刷新：只用 DISPLAYCONFIG 查当前链路的编码/位深/HDR */
static void fmt_refresh_from_dc(void)
{
    UINT32 np = 0, nm = 0, i;
    DISPLAYCONFIG_PATH_INFO *paths;
    DISPLAYCONFIG_MODE_INFO *modes;
    const UINT32 flags = QDC_ONLY_ACTIVE_PATHS;
    WCHAR want[32] = {0};
    const char *dev;

    g_fmtEnc = -1; g_fmtBpc = 0; g_fmtHdr = -1;
    /* sel_dev() 定义在后面，这里直接取，避免加前向声明 */
    dev = (g_tmonSel >= 0 && g_tmonSel < g_tmonN) ? g_tmon[g_tmonSel].devName : NULL;
    if (dev && dev[0]) MultiByteToWideChar(CP_ACP, 0, dev, -1, want, 32);
    if (GetDisplayConfigBufferSizes(flags, &np, &nm) != 0) return;
    paths = (DISPLAYCONFIG_PATH_INFO *)calloc(np, sizeof(*paths));
    modes = (DISPLAYCONFIG_MODE_INFO *)calloc(nm, sizeof(*modes));
    if (!paths || !modes || QueryDisplayConfig(flags, &np, paths, &nm, modes, NULL) != 0) {
        free(paths); free(modes);
        return;
    }
    for (i = 0; i < np; i++) {
        DISPLAYCONFIG_GET_ADVANCED_COLOR_INFO ci;
        if (!(paths[i].flags & DISPLAYCONFIG_PATH_ACTIVE)) continue;
        /* 多屏时必须只认“所选那台显示器”：以前这里取的是第一个活动输出，
           接了第二块屏时会读到别人的 HDR/位深，按钮文字就跟着乱跳。 */
        if (want[0]) {
            DISPLAYCONFIG_SOURCE_DEVICE_NAME sn;
            ZeroMemory(&sn, sizeof(sn));
            sn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_SOURCE_NAME;
            sn.header.size = sizeof(sn);
            sn.header.adapterId = paths[i].sourceInfo.adapterId;
            sn.header.id = paths[i].sourceInfo.id;
            if (DisplayConfigGetDeviceInfo(&sn.header) != 0) continue;
            if (_wcsicmp(sn.viewGdiDeviceName, want) != 0) continue;
        }
        ZeroMemory(&ci, sizeof(ci));
        ci.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_ADVANCED_COLOR_INFO;
        ci.header.size = sizeof(ci);
        ci.header.adapterId = paths[i].targetInfo.adapterId;
        ci.header.id = paths[i].targetInfo.id;
        if (DisplayConfigGetDeviceInfo(&ci.header) == 0) {
            g_fmtEnc = ((int)ci.colorEncoding <= 3) ? (int)ci.colorEncoding : 0;
            g_fmtBpc = (int)ci.bitsPerColorChannel;
            g_fmtHdr = ci.advancedColorEnabled ? 1 : 0;
            /* 用 INFO_2 的 activeColorMode 校正：只有真正 HDR 才算 HDR，
               ACM(WCG) 下的 SDR 桌面不算 —— 否则 10bit 一律被标成 HDR。 */
            {
                ACI2_T a2;
                ZeroMemory(&a2, sizeof(a2));
                a2.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_ADVANCED_COLOR_INFO_2;
                a2.header.size = sizeof(a2);
                a2.header.adapterId = paths[i].targetInfo.adapterId;
                a2.header.id = paths[i].targetInfo.id;
                if (DisplayConfigGetDeviceInfo(&a2.header) == 0) {
                    g_fmtHdr = (a2.activeColorMode == AC2_HDR) ? 1 : 0;
                    if ((int)a2.bitsPerColorChannel > 0)
                        g_fmtBpc = (int)a2.bitsPerColorChannel;
                    if ((int)a2.colorEncoding <= 3)
                        g_fmtEnc = (int)a2.colorEncoding;
                }
            }
            /* 顺手把同一份数据写回 g_ep：HDR 按钮的文字就靠它。
               以前这里只更新 g_fmt*，g_ep 只有 edid_check() 时才刷，
               于是外部（Win 设置/显卡驱动）改了 HDR，按钮要等下次读 EDID 才跟上。
               文件模式下不能写：那份报告校验的是用户选中的 EDID 文件，
               掺进当前机器的实时状态就“张冠李戴”了。 */
            if (!g_edidFile[0]) {
                g_ep.acValid     = TRUE;
                g_ep.acSupported = ci.advancedColorSupported ? TRUE : FALSE;
                g_ep.acEnabled   = ci.advancedColorEnabled ? TRUE : FALSE;
                g_ep.acWide      = ci.wideColorEnforced ? TRUE : FALSE;
                g_ep.acBits      = (int)ci.bitsPerColorChannel;
                g_ep.acEnc       = ((int)ci.colorEncoding <= 3) ? (int)ci.colorEncoding : 0;
            }
        }
        break;      /* 已锁定目标显示器，后面的活动输出不再看 */
    }
    free(paths); free(modes);
}

/* 开/关“高级颜色(HDR)”：这是 Windows 唯一公开的、能改变链路位深的开关。
   注意：DisplayConfigSetDeviceInfo 返回 S_OK 只代表"请求被接受"，
   驱动异步生效、或者显示器/线材不支持时状态并不会真的变。
   所以这里切完必须回读一次，用实际状态判断成功与否 —— 否则按钮文字
   会跟真实状态脱节（用户看到的就是"点了没变化"）。 */
static BOOL fmt_set_hdr(BOOL on, int polls)
{
    HRESULT hr;
    int i;
    if (polls < 1) polls = 1;
    if (g_ep.acSupported == FALSE && on) return FALSE;
    hr = set_advanced_color_state_ex(on ? TRUE : FALSE);
    if (FAILED(hr)) return FALSE;
    /* 驱动切换是异步的：每 150ms 回读一次，最多 polls 次。
       手动点按钮给 10 次（1.5s，宁可多等也要给准话）；
       循环切换里只给 2 次（300ms）—— 那是定时器回调，阻塞久了循环节奏就乱了。 */
    for (i = 0; i < polls; i++) {
        Sleep(150);
        fmt_refresh_from_dc();
        if (g_ep.acValid && (g_ep.acEnabled ? TRUE : FALSE) == (on ? TRUE : FALSE))
            return TRUE;
    }
    return FALSE;      /* 请求被接受但状态没变：按失败处理，别骗用户 */
}


static Finding    g_find[MAX_FIND];
static int        g_findN = 0;
static int        g_findQuiet = 0;      /* 安静模式：解析基线时不产生 finding */
static TCHAR      g_report[40000];
static int        g_reportLen = 0;
static TCHAR      g_diff[24000];        /* 基线对比结果，随后追加到 g_report */

/* 本次读取同一显示器时各路来源（注册表直读 / SetupAPI / WMI / 扫描）的候选 */
typedef struct { TCHAR note[88]; DWORD len; BYTE blk0[128]; BOOL hasBlk0; } EdidSource;
static EdidSource g_src[10];
static int        g_srcN = 0;
static BOOL       g_srcConsistent = TRUE;
static TCHAR      g_srcChosen[200] = _T("");
static void   edid_check(void);
static void   gamut_eval(const double R[2], const double G[2], const double B[2], EdidParsed *P);
static BOOL   monitor_rect_for_dev(const char *dev, RECT *out);
static void   opm_query(EdidParsed *P, const char *dev);
static void   advcolor_query(EdidParsed *P, const char *dev);
static void   save_baseline(HWND hwnd);
static void   diff_baseline(HWND hwnd);
static void   export_report(HWND hwnd);
static void   export_html(HWND hwnd);
static void   show_report(void);
static void   report_append(const TCHAR *txt);
static void   baseline_path(TCHAR *out, int cch);
static BOOL   edid_load_file(const TCHAR *path);
static BOOL   edid_gpu_ids(WORD *mfg, WORD *prod, TCHAR *friendly, int cch);

static void   update_status(void);
static void   set_text_changed(HWND h, const TCHAR *s);
static void   set_status_line(int i, const TCHAR *txt);
static void   paint_status_lines(HDC dc);
static void   refresh_list_text(void);
static void   update_select_all_button(void);
static void   layout_tab_children(HWND hwnd);
static void   layout_all(HWND hwnd);
static UINT   get_window_dpi(HWND hwnd);
static void   pattern_reposition(void);
static void   rebuild_ui(HWND hwnd);
static void   clamp_window(HWND hwnd);
static void   enforce_window_size(HWND hwnd);
static void   loop_set_ui_enabled(BOOL looping);
static void   show_tab(int sel);
static void   pattern_set_mode(HWND hwnd, int mode);
static void   pattern_advance(HWND hwnd);
static void   pattern_hide(HWND hwnd);
static void   pattern_close_by_user(HWND hwnd);
static LRESULT CALLBACK TestWndProc(HWND, UINT, WPARAM, LPARAM);

static UINT get_system_dpi(void)
{
    HMODULE u = GetModuleHandleW(L"user32");
    if (u) {
        typedef UINT (WINAPI *PGetDpiForSystem)(void);
        PGetDpiForSystem f = (PGetDpiForSystem)GetProcAddress(u, "GetDpiForSystem");
        if (f) { UINT r = f(); if (r) return r; }
    }
    { HDC s = GetDC(0); UINT d = (UINT)GetDeviceCaps(s, LOGPIXELSY);
      ReleaseDC(0, s); return d ? d : 96; }
}

/* 窗口当前所在显示器的真实 DPI。
   注意：PerMonitorV2 进程里 GetDpiForSystem() 给的是“系统 DPI”，在缩放不是
   100% 的机器上会和窗口实际 DPI 差一档。用它算布局，窗口边框和控件就会按两个
   比例排，运行中一有 DPI 事件就错位——所以这里统一以窗口 DPI 为准。 */
static UINT get_window_dpi(HWND hwnd)
{
    if (hwnd) {
        HMODULE u = GetModuleHandleW(L"user32");
        if (u) {
            typedef UINT (WINAPI *PFnGetDpiForWindow)(HWND);
            PFnGetDpiForWindow f =
                (PFnGetDpiForWindow)GetProcAddress(u, "GetDpiForWindow");
            if (f) { UINT r = f(hwnd); if (r) return r; }
        }
    }
    return get_system_dpi();
}

/* 按指定 DPI 计算整窗矩形（优先用 Win10 1607+ 的 AdjustWindowRectExForDpi） */
static void adjust_window_rect_dpi(RECT *rc, DWORD style, BOOL menu, UINT dpi)
{
    static BOOL tried = FALSE;
    static FARPROC proc = NULL;
    if (!tried) {
        HMODULE u = GetModuleHandleW(L"user32");
        if (u) proc = GetProcAddress(u, "AdjustWindowRectExForDpi");
        tried = TRUE;
    }
    if (proc) {
        typedef BOOL (WINAPI *PFn)(LPRECT, DWORD, BOOL, DWORD, UINT);
        ((PFn)(void (*)(void))proc)(rc, style, menu, 0, dpi);
    } else {
        AdjustWindowRectEx(rc, style, menu, 0);
    }
}

/* 窗口可缩放：界面按“客户区能装下 600×396 的比例”整体缩放（等比，不变形）。
   g_scalePct 指定了固定比例时（界面缩放下拉），窗口维持固定尺寸、不可拉伸。 */
static BOOL is_resizable_window(void) { return TRUE; }   /* 任何时候都能拉 */

static UINT dpi_for_client(int cw, int ch)
{
    UINT d1, d2, d;
    if (cw <= 0 || ch <= 0) return g_dpi;
    d1 = (UINT)((long)cw * 96 / CLI_W);
    d2 = (UINT)((long)ch * 96 / CLI_H);
    d = (d1 < d2) ? d1 : d2;
    if (d < 72) d = 72;
    if (d > 300) d = 300;
    return d;
}

/* 布局 DPI：默认跟随窗口所在的显示器 DPI（5K/4K 上不会变成蚂蚁字），
   只按“工作区 90%”兜底，避免窗口比屏幕还大。
   命令行 --scale N 可强制 96*N/100 的固定比例（例如 --scale 150）。 */
static UINT compute_layout_dpi(UINT sysdpi)
{
    UINT d = sysdpi ? sysdpi : 96;
    int limitW = WIN_LIMIT_W, limitH = WIN_LIMIT_H;
    RECT wa;
    /* 用户明确选了百分比：就严格按这个百分比，不再按工作区去“试探性缩小”。
       以前这里会继续往下减 d，导致选 100% 结果出来却是 64 之类 ——
       “设任何百分比都像 100%”就是这么来的。 */
    if (g_scalePct > 0) return (UINT)(96 * g_scalePct / 100);
    if (SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) {
        int aw = wa.right - wa.left, ah = wa.bottom - wa.top;
        if (aw > 0) limitW = aw * 9 / 10;      /* 跟随屏幕大小，不再死卡 640×480 */
        if (ah > 0) limitH = ah * 9 / 10;
    }
    for (;;) {
        RECT rc; int w, h;
        rc.left = rc.top = 0;
        rc.right = PX_AT(CLI_W, d); rc.bottom = PX_AT(CLI_H, d);
        adjust_window_rect_dpi(&rc, WIN_STYLE, FALSE, sysdpi ? sysdpi : 96);
        w = rc.right - rc.left; h = rc.bottom - rc.top;
        if ((w <= limitW && h <= limitH) || d <= 60) return d;
        d -= 4;
    }
}

/* 当前布局下整窗的宽高。
   客户区按布局 DPI（g_dpi）算，非客户区按窗口真实 DPI 算，两者都是物理像素；
   混用系统 DPI 会让 SetWindowPos 之后的客户区和控件布局对不上，也是错位来源。 */
static void window_size_for_layout(HWND hwnd, int *pw, int *ph)
{
    RECT rc;
    UINT frameDpi = hwnd ? get_window_dpi(hwnd) : g_sysDpi;
    rc.left = rc.top = 0;
    rc.right = PX(CLI_W); rc.bottom = PX(CLI_H);
    adjust_window_rect_dpi(&rc, WIN_STYLE, FALSE, frameDpi);
    *pw = rc.right - rc.left; *ph = rc.bottom - rc.top;
}

/* 雅黑 UI，行高与系统默认字体一致（基准 -11@96），ClearType，清晰美观 */
static HFONT make_font(UINT dpi, const WCHAR *face, int weight)
{
    LOGFONTW lf; HFONT f;
    ZeroMemory(&lf, sizeof(lf));
    /* 11px 的微软雅黑在 100% 缩放下偏挤，中文字形发糊；12px（≈9pt）
       既保持整窗 600×396 不变，又能让表格与标签读起来更舒展。 */
    lf.lfHeight = -MulDiv(12, (int)(dpi ? dpi : 96), 96);
    lf.lfWeight = weight;
    lf.lfQuality = CLEARTYPE_QUALITY;
    lf.lfCharSet = DEFAULT_CHARSET;
    wcsncpy(lf.lfFaceName, face, 31);
    lf.lfFaceName[31] = 0;
    f = CreateFontIndirectW(&lf);
    if (!f) { wcscpy(lf.lfFaceName, L"Segoe UI"); f = CreateFontIndirectW(&lf); }
    return f;
}
static HFONT make_ui_font(UINT dpi)   { return make_font(dpi, L"Microsoft YaHei UI", FW_NORMAL); }
static HFONT make_ui_font_bold(UINT dpi) { return make_font(dpi, L"Microsoft YaHei UI", FW_SEMIBOLD); }
static HFONT make_mono_font(UINT dpi) { return make_font(dpi, L"Consolas", FW_NORMAL); }

/* 销毁所有子控件（DPI 变化后重建界面用） */
static void destroy_children(HWND hwnd)
{
    HWND c;
    while ((c = FindWindowExW(hwnd, NULL, NULL, NULL)) != NULL)
        DestroyWindow(c);
}
static BOOL   g_haveSel = FALSE;

static const GUID GUID_MONITOR_CLASS =
    { 0x4d36e96e, 0xe325, 0x11ce, { 0xbf, 0xc1, 0x08, 0x00, 0x2b, 0xe1, 0x03, 0x18 } };

/* ---------- 排序 ---------- */
static int cmp_mode(const void *a, const void *b)
{
    const Mode *x = (const Mode *)a, *y = (const Mode *)b;
    if (x->w != y->w) return (x->w < y->w) ? -1 : 1;
    if (x->h != y->h) return (x->h < y->h) ? -1 : 1;
    if (x->freq != y->freq) return (x->freq < y->freq) ? -1 : 1;
    return 0;
}

/* ---------- EDID 解析 ---------- */
static void edid_add_src(DWORD w, DWORD h, DWORD freq, char src)
{
    int k;
    if (w == 0 || h == 0 || freq == 0) return;
    for (k = 0; k < g_edidCount; k++)
        if (g_edid[k].w == w && g_edid[k].h == h && g_edid[k].freq == freq)
            return;
    if (g_edidCount < MAX_MODES)
        g_edid[g_edidCount++] = (EdidMode){ w, h, freq, src };
}

static int parse_dtd_src(const BYTE *d, char src)
{
    DWORD clk = (d[0] | (d[1] << 8)) * 10000;
    DWORD hact, hblk, vact, vblk, htot, vtot, freq;

    if (clk == 0) {
        if (d[3] == 0xFC) {
            char nm[14]; int j, n = 0;
            for (j = 5; j < 18 && j < 5 + 13; j++)
                if (d[j] >= 0x20 && d[j] < 0x7F) nm[n++] = (char)d[j];
            nm[n] = 0;
            if (n > 0)
                XSNPRINTF(g_monitorName, sizeof(g_monitorName) / sizeof(TCHAR),
                          _T("%hs"), nm);
        }
        return 0;
    }
    hact = d[2] | ((d[4] & 0xF0) << 4);
    hblk = d[3] | ((d[4] & 0x0F) << 8);
    vact = d[5] | ((d[7] & 0xF0) << 4);
    vblk = d[6] | ((d[7] & 0x0F) << 8);
    htot = hact + hblk; vtot = vact + vblk;
    if (htot == 0 || vtot == 0) return 0;
    freq = (DWORD)((double)clk / (double)htot / (double)vtot + 0.5);
    if (freq < 20 || freq > 2000) return 0;
    edid_add_src(hact, vact, freq, src);
    return 1;
}
static int parse_dtd(const BYTE *d) { return parse_dtd_src(d, 'D'); }

typedef struct { BYTE vic; DWORD w, h, freq; } VicEnt;
static const VicEnt g_vicTab[] = {
        {   1,   640,   480,  60 },
        {   2,   720,   480,  60 },
        {   3,   720,   480,  60 },
        {   4,  1280,   720,  60 },
        {   8,   720,   240,  60 },
        {   9,   720,   240,  60 },
        {  12,  2880,   240,  60 },
        {  13,  2880,   240,  60 },
        {  14,  1440,   480,  60 },
        {  15,  1440,   480,  60 },
        {  16,  1920,  1080,  60 },
        {  17,   720,   576,  50 },
        {  18,   720,   576,  50 },
        {  19,  1280,   720,  50 },
        {  23,   720,   288,  50 },
        {  24,   720,   288,  50 },
        {  27,  2880,   288,  50 },
        {  28,  2880,   288,  50 },
        {  29,  1440,   576,  50 },
        {  30,  1440,   576,  50 },
        {  31,  1920,  1080,  50 },
        {  32,  1920,  1080,  24 },
        {  33,  1920,  1080,  25 },
        {  34,  1920,  1080,  30 },
        {  35,  2880,   480,  60 },
        {  36,  2880,   480,  60 },
        {  37,  2880,   576,  50 },
        {  38,  2880,   576,  50 },
        {  41,  1280,   720, 100 },
        {  42,   720,   576, 100 },
        {  43,   720,   576, 100 },
        {  47,  1280,   720, 120 },
        {  48,   720,   480, 120 },
        {  49,   720,   480, 120 },
        {  52,   720,   576, 200 },
        {  53,   720,   576, 200 },
        {  56,   720,   480, 240 },
        {  57,   720,   480, 240 },
        {  60,  1280,   720,  24 },
        {  61,  1280,   720,  25 },
        {  62,  1280,   720,  30 },
        {  63,  1920,  1080, 120 },
        {  64,  1920,  1080, 100 },
        {  65,  1280,   720,  24 },
        {  66,  1280,   720,  25 },
        {  67,  1280,   720,  30 },
        {  68,  1280,   720,  50 },
        {  69,  1280,   720,  60 },
        {  70,  1280,   720, 100 },
        {  71,  1280,   720, 120 },
        {  72,  1920,  1080,  24 },
        {  73,  1920,  1080,  25 },
        {  74,  1920,  1080,  30 },
        {  75,  1920,  1080,  50 },
        {  76,  1920,  1080,  60 },
        {  77,  1920,  1080, 100 },
        {  78,  1920,  1080, 120 },
        {  79,  1680,   720,  24 },
        {  80,  1680,   720,  25 },
        {  81,  1680,   720,  30 },
        {  82,  1680,   720,  50 },
        {  83,  1680,   720,  60 },
        {  84,  1680,   720, 100 },
        {  85,  1680,   720, 120 },
        {  86,  2560,  1080,  24 },
        {  87,  2560,  1080,  25 },
        {  88,  2560,  1080,  30 },
        {  89,  2560,  1080,  50 },
        {  90,  2560,  1080,  60 },
        {  91,  2560,  1080, 100 },
        {  92,  2560,  1080, 120 },
        {  93,  3840,  2160,  24 },
        {  94,  3840,  2160,  25 },
        {  95,  3840,  2160,  30 },
        {  96,  3840,  2160,  50 },
        {  97,  3840,  2160,  60 },
        {  98,  4096,  2160,  24 },
        {  99,  4096,  2160,  25 },
        { 100,  4096,  2160,  30 },
        { 101,  4096,  2160,  50 },
        { 102,  4096,  2160,  60 },
        { 103,  3840,  2160,  24 },
        { 104,  3840,  2160,  25 },
        { 105,  3840,  2160,  30 },
        { 106,  3840,  2160,  50 },
        { 107,  3840,  2160,  60 },
        { 108,  1280,   720,  48 },
        { 109,  1280,   720,  48 },
        { 110,  1680,   720,  48 },
        { 111,  1920,  1080,  48 },
        { 112,  1920,  1080,  48 },
        { 113,  2560,  1080,  48 },
        { 114,  3840,  2160,  48 },
        { 115,  4096,  2160,  48 },
        { 116,  3840,  2160,  48 },
        { 117,  3840,  2160, 100 },
        { 118,  3840,  2160, 120 },
        { 119,  3840,  2160, 100 },
        { 120,  3840,  2160, 120 },
        { 121,  5120,  2160,  24 },
        { 122,  5120,  2160,  25 },
        { 123,  5120,  2160,  30 },
        { 124,  5120,  2160,  48 },
        { 125,  5120,  2160,  50 },
        { 126,  5120,  2160,  60 },
        { 127,  5120,  2160, 100 },
        { 193,  5120,  2160, 120 },
        { 194,  7680,  4320,  24 },
        { 195,  7680,  4320,  25 },
        { 196,  7680,  4320,  30 },
        { 197,  7680,  4320,  48 },
        { 198,  7680,  4320,  50 },
        { 199,  7680,  4320,  60 },
        { 200,  7680,  4320, 100 },
        { 201,  7680,  4320, 120 },
        { 202,  7680,  4320,  24 },
        { 203,  7680,  4320,  25 },
        { 204,  7680,  4320,  30 },
        { 205,  7680,  4320,  48 },
        { 206,  7680,  4320,  50 },
        { 207,  7680,  4320,  60 },
        { 208,  7680,  4320, 100 },
        { 209,  7680,  4320, 120 },
        { 210, 10240,  4320,  24 },
        { 211, 10240,  4320,  25 },
        { 212, 10240,  4320,  30 },
        { 213, 10240,  4320,  48 },
        { 214, 10240,  4320,  50 },
        { 215, 10240,  4320,  60 },
        { 216, 10240,  4320, 100 },
        { 217, 10240,  4320, 120 },
        { 218,  4096,  2160, 100 },
        { 219,  4096,  2160, 120 },
};
/* 查 VIC 名称表（同时供模式解析与报告使用） */
static int vic_lookup(BYTE vic, DWORD *w, DWORD *h, DWORD *f)
{
    int i;
    for (i = 0; i < (int)(sizeof(g_vicTab) / sizeof(g_vicTab[0])); i++)
        if (g_vicTab[i].vic == vic) {
            if (w) *w = g_vicTab[i].w;
            if (h) *h = g_vicTab[i].h;
            if (f) *f = g_vicTab[i].freq;
            return 1;
        }
    return 0;
}


/* VIC 名称表（取自参考工具 edidcheck.py，覆盖 CTA-861 全部常见 VIC）：
   用于 EDID-034 判定与“数值表未收录时”的模式推断兜底。 */
typedef struct { int vic; const TCHAR *name; } VicNameEnt;
static const VicNameEnt g_vicNameTab[] = {
    {   1, _T("640x480@60Hz 4:3") },
    {   2, _T("720x480@60Hz 4:3") },
    {   3, _T("720x480@60Hz 16:9") },
    {   4, _T("1280x720@60Hz 16:9") },
    {   5, _T("1920x1080i@60Hz 16:9") },
    {   6, _T("720(1440)x480i@60Hz 4:3") },
    {   7, _T("720(1440)x480i@60Hz 16:9") },
    {   8, _T("720(1440)x240@60Hz 4:3") },
    {   9, _T("720(1440)x240@60Hz 16:9") },
    {  10, _T("2880x480i@60Hz 4:3") },
    {  11, _T("2880x480i@60Hz 16:9") },
    {  12, _T("2880x240@60Hz 4:3") },
    {  13, _T("2880x240@60Hz 16:9") },
    {  14, _T("1440x480@60Hz 4:3") },
    {  15, _T("1440x480@60Hz 16:9") },
    {  16, _T("1920x1080@60Hz 16:9") },
    {  17, _T("720x576@50Hz 4:3") },
    {  18, _T("720x576@50Hz 16:9") },
    {  19, _T("1280x720@50Hz 16:9") },
    {  20, _T("1920x1080i@50Hz 16:9") },
    {  21, _T("720(1440)x576i@50Hz 4:3") },
    {  22, _T("720(1440)x576i@50Hz 16:9") },
    {  23, _T("720(1440)x288@50Hz 4:3") },
    {  24, _T("720(1440)x288@50Hz 16:9") },
    {  25, _T("2880x576i@50Hz 4:3") },
    {  26, _T("2880x576i@50Hz 16:9") },
    {  27, _T("2880x288@50Hz 4:3") },
    {  28, _T("2880x288@50Hz 16:9") },
    {  29, _T("1440x576@50Hz 4:3") },
    {  30, _T("1440x576@50Hz 16:9") },
    {  31, _T("1920x1080@50Hz 16:9") },
    {  32, _T("1920x1080@24Hz 16:9") },
    {  33, _T("1920x1080@25Hz 16:9") },
    {  34, _T("1920x1080@30Hz 16:9") },
    {  35, _T("2880x480@60Hz 4:3") },
    {  36, _T("2880x480@60Hz 16:9") },
    {  37, _T("2880x576@50Hz 4:3") },
    {  38, _T("2880x576@50Hz 16:9") },
    {  39, _T("1920x1080i@50Hz 16:9") },
    {  40, _T("1920x1080i@100Hz 16:9") },
    {  41, _T("1280x720@100Hz 16:9") },
    {  42, _T("720x576@100Hz 4:3") },
    {  43, _T("720x576@100Hz 16:9") },
    {  44, _T("720(1440)x576i@100Hz 4:3") },
    {  45, _T("720(1440)x576i@100Hz 16:9") },
    {  46, _T("1920x1080i@120Hz 16:9") },
    {  47, _T("1280x720@120Hz 16:9") },
    {  48, _T("720x480@120Hz 4:3") },
    {  49, _T("720x480@120Hz 16:9") },
    {  50, _T("720(1440)x480i@120Hz 4:3") },
    {  51, _T("720(1440)x480i@120Hz 16:9") },
    {  52, _T("720x576@200Hz 4:3") },
    {  53, _T("720x576@200Hz 16:9") },
    {  54, _T("720(1440)x576i@200Hz 4:3") },
    {  55, _T("720(1440)x576i@200Hz 16:9") },
    {  56, _T("720x480@240Hz 4:3") },
    {  57, _T("720x480@240Hz 16:9") },
    {  58, _T("720(1440)x480i@240Hz 4:3") },
    {  59, _T("720(1440)x480i@240Hz 16:9") },
    {  60, _T("1280x720@24Hz 16:9") },
    {  61, _T("1280x720@25Hz 16:9") },
    {  62, _T("1280x720@30Hz 16:9") },
    {  63, _T("1920x1080@120Hz 16:9") },
    {  64, _T("1920x1080@100Hz 16:9") },
    {  65, _T("1280x720@24Hz 64:27") },
    {  66, _T("1280x720@25Hz 64:27") },
    {  67, _T("1280x720@30Hz 64:27") },
    {  68, _T("1280x720@50Hz 64:27") },
    {  69, _T("1280x720@60Hz 64:27") },
    {  70, _T("1280x720@100Hz 64:27") },
    {  71, _T("1280x720@120Hz 64:27") },
    {  72, _T("1920x1080@24Hz 64:27") },
    {  73, _T("1920x1080@25Hz 64:27") },
    {  74, _T("1920x1080@30Hz 64:27") },
    {  75, _T("1920x1080@50Hz 64:27") },
    {  76, _T("1920x1080@60Hz 64:27") },
    {  77, _T("1920x1080@100Hz 64:27") },
    {  78, _T("1920x1080@120Hz 64:27") },
    {  79, _T("1680x720@24Hz 64:27") },
    {  80, _T("1680x720@25Hz 64:27") },
    {  81, _T("1680x720@30Hz 64:27") },
    {  82, _T("1680x720@50Hz 64:27") },
    {  83, _T("1680x720@60Hz 64:27") },
    {  84, _T("1680x720@100Hz 64:27") },
    {  85, _T("1680x720@120Hz 64:27") },
    {  86, _T("2560x1080@24Hz 64:27") },
    {  87, _T("2560x1080@25Hz 64:27") },
    {  88, _T("2560x1080@30Hz 64:27") },
    {  89, _T("2560x1080@50Hz 64:27") },
    {  90, _T("2560x1080@60Hz 64:27") },
    {  91, _T("2560x1080@100Hz 64:27") },
    {  92, _T("2560x1080@120Hz 64:27") },
    {  93, _T("3840x2160@24Hz 16:9") },
    {  94, _T("3840x2160@25Hz 16:9") },
    {  95, _T("3840x2160@30Hz 16:9") },
    {  96, _T("3840x2160@50Hz 16:9") },
    {  97, _T("3840x2160@60Hz 16:9") },
    {  98, _T("4096x2160@24Hz 256:135") },
    {  99, _T("4096x2160@25Hz 256:135") },
    { 100, _T("4096x2160@30Hz 256:135") },
    { 101, _T("4096x2160@50Hz 256:135") },
    { 102, _T("4096x2160@60Hz 256:135") },
    { 103, _T("3840x2160@24Hz 64:27") },
    { 104, _T("3840x2160@25Hz 64:27") },
    { 105, _T("3840x2160@30Hz 64:27") },
    { 106, _T("3840x2160@50Hz 64:27") },
    { 107, _T("3840x2160@60Hz 64:27") },
    { 108, _T("1280x720@48Hz 16:9") },
    { 109, _T("1280x720@48Hz 64:27") },
    { 110, _T("1680x720@48Hz 64:27") },
    { 111, _T("1920x1080@48Hz 16:9") },
    { 112, _T("1920x1080@48Hz 64:27") },
    { 113, _T("2560x1080@48Hz 64:27") },
    { 114, _T("3840x2160@48Hz 16:9") },
    { 115, _T("4096x2160@48Hz 256:135") },
    { 116, _T("3840x2160@48Hz 64:27") },
    { 117, _T("3840x2160@100Hz 16:9") },
    { 118, _T("3840x2160@120Hz 16:9") },
    { 119, _T("3840x2160@100Hz 64:27") },
    { 120, _T("3840x2160@120Hz 64:27") },
    { 121, _T("5120x2160@24Hz 64:27") },
    { 122, _T("5120x2160@25Hz 64:27") },
    { 123, _T("5120x2160@30Hz 64:27") },
    { 124, _T("5120x2160@48Hz 64:27") },
    { 125, _T("5120x2160@50Hz 64:27") },
    { 126, _T("5120x2160@60Hz 64:27") },
    { 127, _T("5120x2160@100Hz 64:27") },
    { 193, _T("5120x2160@120Hz 64:27") },
    { 194, _T("7680x4320@24Hz 16:9") },
    { 195, _T("7680x4320@25Hz 16:9") },
    { 196, _T("7680x4320@30Hz 16:9") },
    { 197, _T("7680x4320@48Hz 16:9") },
    { 198, _T("7680x4320@50Hz 16:9") },
    { 199, _T("7680x4320@60Hz 16:9") },
    { 200, _T("7680x4320@100Hz 16:9") },
    { 201, _T("7680x4320@120Hz 16:9") },
    { 202, _T("7680x4320@24Hz 64:27") },
    { 203, _T("7680x4320@25Hz 64:27") },
    { 204, _T("7680x4320@30Hz 64:27") },
    { 205, _T("7680x4320@48Hz 64:27") },
    { 206, _T("7680x4320@50Hz 64:27") },
    { 207, _T("7680x4320@60Hz 64:27") },
    { 208, _T("7680x4320@100Hz 64:27") },
    { 209, _T("7680x4320@120Hz 64:27") },
    { 210, _T("10240x4320@24Hz 64:27") },
    { 211, _T("10240x4320@25Hz 64:27") },
    { 212, _T("10240x4320@30Hz 64:27") },
    { 213, _T("10240x4320@48Hz 64:27") },
    { 214, _T("10240x4320@50Hz 64:27") },
    { 215, _T("10240x4320@60Hz 64:27") },
    { 216, _T("10240x4320@100Hz 64:27") },
    { 217, _T("10240x4320@120Hz 64:27") },
    { 218, _T("4096x2160@100Hz 256:135") },
    { 219, _T("4096x2160@120Hz 256:135") },
};

static const TCHAR *vic_name_of(int vic)
{
    int i;
    for (i = 0; i < (int)(sizeof(g_vicNameTab) / sizeof(g_vicNameTab[0])); i++)
        if (g_vicNameTab[i].vic == vic) return g_vicNameTab[i].name;
    return NULL;
}

/* 从名称里取 宽x高@刷新率（仅逐行扫描且能解析的条目）；解析不到返回 FALSE */
static BOOL vic_name_dims(const TCHAR *n, DWORD *w, DWORD *h, DWORD *f)
{
    TCHAR buf[96];
    const TCHAR *p;
    int a = 0, b = 0, c = 0;
    if (!n || !n[0]) return FALSE;
    if (_tcsstr(n, _T("i@"))) return FALSE;          /* 隔行条目不当作桌面模式 */
    if (_tcsstr(n, _T("("))) return FALSE;            /* 720(1440)x 这类压缩形式跳过 */
    _tcsncpy(buf, n, 95); buf[95] = 0;
    p = buf;
    if (_stscanf(p, _T("%dx%d@%dHz"), &a, &b, &c) != 3) return FALSE;
    if (a < 300 || b < 200 || c < 20 || c > 2000) return FALSE;
    *w = (DWORD)a; *h = (DWORD)b; *f = (DWORD)c;
    return TRUE;
}

static void edid_add_vic(BYTE vic)
{
    DWORD w, h, f;
    /* CTA 视频数据块里 VIC 的 bit7 是 “native/首选” 标志，不是编号的一部分。
       不屏蔽的话 1920x1080@60（VIC16|0x80 = 0x90）会被当成 VIC 144 去查表，
       查不到就把这个模式丢了。 */
    vic = (BYTE)(vic & 0x7F);
    if (vic == 0) return;
    if (vic_lookup(vic, &w, &h, &f)) edid_add_src(w, h, f, 'V');
    else if (vic_name_dims(vic_name_of(vic), &w, &h, &f)) edid_add_src(w, h, f, 'V');
}

static void parse_edid_block(const BYTE *e)
{
    static const struct { DWORD w, h, freq; int byte, bit; } est[] = {
        {  720,  400,  70, 35, 7 }, {  720,  400,  88, 35, 6 },
        {  640,  480,  60, 35, 5 }, {  640,  480,  67, 35, 4 },
        {  640,  480,  72, 35, 3 }, {  640,  480,  75, 35, 2 },
        {  800,  600,  56, 35, 1 }, {  800,  600,  60, 35, 0 },
        {  800,  600,  72, 36, 7 }, {  800,  600,  75, 36, 6 },
        {  832,  624,  75, 36, 5 }, { 1024,  768,  87, 36, 4 },
        { 1024,  768,  60, 36, 3 }, { 1024,  768,  70, 36, 2 },
        { 1024,  768,  75, 36, 1 }, { 1280, 1024,  75, 36, 0 },
        { 1152,  870,  75, 37, 7 },
    };
    int j;

    for (j = 0; j < (int)(sizeof(est) / sizeof(est[0])); j++)
        if (e[est[j].byte] & (1 << est[j].bit))
            edid_add_src(est[j].w, est[j].h, est[j].freq, 'E');

    for (j = 0; j < 8; j++) {
        BYTE b1 = e[38 + j * 2], b2 = e[39 + j * 2];
        DWORD h, v, rate;
        /* 未使用标记是 0x01,0x01。b1==0 时 h 会被算成 248（(0+31)*8），
           于是凭空多出一条 “248×155@60” 这种不存在的模式 —— 必须跳过。 */
        if (b1 == 0 || (b1 == 1 && b2 == 1)) continue;
        h = ((DWORD)b1 + 31) * 8;
        /* EDID 标准时序：低 6 位存的是“刷新率 - 60”（60..123Hz）。
           以前直接当刷新率用，75Hz 会被解析成 15Hz —— 1440x1080@75、
           960x720@75、1152x864@75 就是这么被漏掉的。 */
        rate = (b2 & 0x3F) + 60;
        switch ((b2 >> 6) & 0x03) {
        case 0: v = h * 10 / 16; break;
        case 1: v = h * 3 / 4;  break;
        case 2: v = h * 4 / 5;  break;
        case 3: v = h * 9 / 16; break;
        default: continue;
        }
        if (v == 0) continue;
        edid_add_src(h, v, rate, 'S');
    }

    /* 基块 4 个详细时序 */
    for (j = 0; j < 4; j++)
        parse_dtd(e + 54 + j * 18);
}

/* ---------- DisplayID 扩展解析 ---------- */
/* 20 字节详细时序：Type I(0x03) 像素时钟单位 10kHz；Type VII(0x22) 单位 1kHz */
static void displayid_detailed_20(const BYTE *t, DWORD unitHz)
{
    unsigned long long pclk;
    DWORD hact, hbl, vact, vbl, htot, vtot, freq;

    /* DisplayID 详细时序：像素时钟与所有尺寸/消隐量均按“实际值 - 1”存储，需 +1 */
    pclk = (unsigned long long)(t[0] | (t[1] << 8) | (t[2] << 16)) + 1;
    pclk *= (unsigned long long)unitHz;
    hact = (t[4]  | (t[5]  << 8)) + 1;
    hbl  = (t[6]  | (t[7]  << 8)) + 1;
    vact = (t[12] | (t[13] << 8)) + 1;
    vbl  = (t[14] | (t[15] << 8)) + 1;
    htot = hact + hbl; vtot = vact + vbl;
    if (pclk == 0 || hact == 0 || vact == 0 || htot == 0 || vtot == 0) return;
    freq = (DWORD)((double)pclk / (double)htot / (double)vtot + 0.5);
    if (freq < 20 || freq > 2000) return;
    edid_add_src(hact, vact, freq, (unitHz == 10000) ? 'I' : '7');
}

/* 公式时序 Type V(0x11,7B)/Type IX(0x24,6B)：显式分辨率 + 刷新率字节 */
static void displayid_formula(const BYTE *t)
{
    DWORD hact = t[1] | (t[2] << 8);
    DWORD vact = t[3] | (t[4] << 8);
    DWORD freq = t[5];
    if (hact && vact && freq >= 20 && freq <= 256)
        edid_add_src(hact, vact, freq, 'F');
}

static void parse_displayid_block(const BYTE *e)
{
    /* byte0=标签 byte1=版本 byte2=数据长度 byte3=主用途 byte4=DisplayID扩展计数，
       数据子块从 byte5 开始 */
    int pos = 5;
    while (pos + 3 <= 127) {
        int tag = e[pos], rev = e[pos + 1], len = e[pos + 2];
        const BYTE *pay = e + pos + 3;
        if (len <= 0) break;
        if (pos + 3 + len > 128) break;

        switch (tag) {
        case 0x03: { /* Type I 详细时序，20B，像素时钟 10kHz */
            int n = len / 20, j;
            for (j = 0; j < n; j++) displayid_detailed_20(pay + j * 20, 10000);
            break; }
        case 0x22: { /* Type VII 详细时序，20B，像素时钟 1kHz */
            int n = len / 20, j;
            for (j = 0; j < n; j++) displayid_detailed_20(pay + j * 20, 1000);
            break; }
        case 0x11: /* Type V 公式，7B */
        case 0x24: { /* Type IX 公式，6B */
            int rec = (tag == 0x11) ? 7 : 6;
            int n = len / rec, j;
            for (j = 0; j < n; j++) displayid_formula(pay + j * rec);
            break; }
        case 0x06: /* Type IV DMT/VIC 码，1B；rev 位7:6=1 表示 CTA VIC */
            if (((rev >> 6) & 3) == 1) { int j;
                for (j = 0; j < len; j++) edid_add_vic(pay[j]); }
            break;
        case 0x23: { /* Type VIII 枚举码，1/2B；rev 位3=码宽，位7:6=类型 */
            int size = (rev & 0x08) ? 2 : 1;
            int type = (rev >> 6) & 3, j;
            if (type == 1 || type == 2)
                for (j = 0; j + size <= len; j += size)
                    edid_add_vic(size == 1 ? pay[j]
                        : (pay[j] | (pay[j + 1] << 8)));
            break; }
        }
        pos += 3 + len;
    }
}

static void parse_edid(const BYTE *edid, DWORD len)
{
    DWORD k;
    if (len < 128) return;
    if (!(edid[0] == 0x00 && edid[1] == 0xFF && edid[2] == 0xFF &&
          edid[3] == 0xFF && edid[4] == 0xFF && edid[5] == 0xFF &&
          edid[6] == 0xFF && edid[7] == 0x00))
        return;

    parse_edid_block(edid);

    /* 兼容基块“扩展块计数”少写的 EDID：某些显示器实际带有 CTA + DisplayID 两个
       扩展块，但 edid[126] 只写 1，导致 DisplayID 整块被跳过。这里按缓冲中实际
       完整 128 字节块数遍历，而不是只信扩展计数。 */
    for (k = 1; 128 * (k + 1) <= len; k++) {
        const BYTE *p; int off;
        p = edid + 128 * k;
        if (p[0] == 0x02) {
            /* byte2 是“详细时序描述符起始偏移”。有些 EDID 没有 DTD 时把它写成 0，
               原来的 while (off < p[2]) 就一个数据块都不解析 —— VIC 全丢。
               这里 d 非法时退化为“扫到 126”。 */
            int dbEnd = ((int)p[2] > 4 && (int)p[2] < 127) ? (int)p[2] : 126;
            off = 4;
            while (off < dbEnd && off < 127) {
                int tag = p[off] >> 5, l = p[off] & 0x1F, j;
                if (tag == 2) {
                    for (j = 0; j < l && off + 1 + j < 128; j++)
                        edid_add_vic(p[off + 1 + j]);
                } else if (tag == 7 && l >= 1) {
                    /* 扩展数据块：0x0E = Y420VDB（只支持 4:2:0 的 VIC 列表）。
                       4K60 这类“仅 4:2:0 可用”的模式就声明在这里，漏解析会少模式。 */
                    int etag = p[off + 1] & 0xFF;
                    if (etag == 0x0E) {
                        for (j = 1; j < l && off + 1 + j < 128; j++)
                            edid_add_vic(p[off + 1 + j]);
                    }
                    /* 0x01 = HDMI Forum VSDB。4K100/4K120（VIC 117/118/119/120）
                       这类高刷模式很多显示器**只**在这个块里声明，SVD 里没有 ——
                       以前完全不看它，于是“EDID 声明”里就少了最高那几档，
                       用户会觉得“我的 4K120 显示器怎么没读到 120Hz”。
                       布局：ext_tag,len, OUI(D8 5D C4), ver, maxTMDS, flags, 数量, VIC… */
                    else if (etag == 0x01 && l >= 8) {
                        const BYTE *q = p + off + 1;
                        if (q[1] == 0xD8 && q[2] == 0x5D && q[3] == 0xC4) {
                            int cnt = q[7] & 0x0F;
                            if (cnt >= 1 && cnt <= l - 7) {
                                int m;
                                for (m = 0; m < cnt; m++) edid_add_vic(q[8 + m]);
                            }
                        }
                    }
                }
                if (l == 0) { off++; continue; }     /* 空块：避免原地打转 */
                off += 1 + l;
            }
            if (p[2] > 0 && p[2] < 127) {
                /* DTD 区是 [p[2], 126]（byte127 是校验和），可用字节数 = 127 - p[2]。
                   以前写 126 - p[2]，DTD 恰好落在 109 起时会少算一条 —— 正好把
                   某些显示器唯一的一条高刷 DTD 丢掉。 */
                int nd = (127 - p[2]) / 18, j;
                if (nd > 6) nd = 6;                  /* 一块最多 6 条 18 字节 DTD */
                for (j = 0; j < nd; j++)
                    if (p[2] + j * 18 + 18 <= 127)
                        parse_dtd_src(p + p[2] + j * 18, 'T');
            }
        } else if (p[0] == 0x70 || p[0] == 0x20) {
            parse_displayid_block(p);
        }
    }
}

/* ---------- EDID 读取 ---------- */
typedef struct {
    char  name[256];
    char  instId[256];
    BYTE  edid[1024];
    DWORD edidLen;
    BOOL  valid;
    BOOL  active;
} MonInfo;

/* 枚举所有“接到桌面/活动中”的显示器（含笔记本内置屏与外接屏），填下拉框数据 */
/* 从 EDID 基块里取 0xFC 描述符的显示器型号名（多屏时用它区分最直观） */
static BOOL edid_monitor_name(const BYTE *e, DWORD len, char *out, int cch)
{
    int i;
    if (!out || cch <= 0) return FALSE;
    out[0] = 0;
    if (!e || len < 128) return FALSE;
    for (i = 0; i < 4; i++) {
        const BYTE *d = e + 54 + i * 18;
        int j, n = 0;
        if (d[0] != 0 || d[1] != 0) continue;      /* 时序描述符，跳过 */
        if (d[3] != 0xFC) continue;                /* 只要名称描述符 */
        for (j = 5; j < 18; j++) {
            BYTE c = d[j];
            if (c == 0x0A || c == 0) break;
            if (c >= 0x20 && c < 0x7F && n < cch - 1) out[n++] = (char)c;
        }
        while (n > 0 && out[n - 1] == ' ') n--;
        out[n] = 0;
        return n > 0;
    }
    return FALSE;
}

/* 枚举实例 ID（如 DISPLAY\HKC27D9\5&..&UID4355）里的“HKC”+“27D9”
   就是 EDID 的厂商码与产品码 —— 用它来判断某份 EDID 是不是这台显示器的，
   比“名字像不像”可靠得多，多屏时尤其重要。 */
static BOOL inst_matches_edid(const char *instId, const BYTE *edid)
{
    const char *p;
    char code[9];
    int i;
    if (!instId || !edid || !instId[0]) return FALSE;
    p = strstr(instId, "DISPLAY\\");
    if (!p) p = strstr(instId, "DISPLAY\\");
    if (!p) {
        p = strchr(instId, '\\');
        if (!p) return FALSE;
        p++;
    } else {
        p += 8;
    }
    if (strlen(p) < 8) return FALSE;
    for (i = 0; i < 8; i++) code[i] = (char)toupper((unsigned char)p[i]);
    code[8] = 0;
    {
        unsigned v = ((unsigned)edid[8] << 8) | edid[9];
        char m[4];
        m[0] = (char)('A' + ((v >> 10) & 0x1F) - 1);
        m[1] = (char)('A' + ((v >> 5) & 0x1F) - 1);
        m[2] = (char)('A' + (v & 0x1F) - 1);
        m[3] = 0;
        if (memcmp(code, m, 3) != 0) return FALSE;
    }
    {
        char hex[5];
        unsigned prod = ((unsigned)edid[10]) | ((unsigned)edid[11] << 8);
        _snprintf(hex, sizeof(hex), "%04X", prod);
        hex[4] = 0;
        if (memcmp(code + 4, hex, 4) != 0) return FALSE;
    }
    return TRUE;
}

static BOOL direct_monitor_edid(const char *monId, BYTE *out, DWORD cap,
                                DWORD *outLen, char *nm);

static void enumerate_target_monitors(void)
{
    DISPLAY_DEVICEA dd, mon; int i;
    g_tmonN = 0;
    dd.cb = sizeof(dd);
    for (i = 0; EnumDisplayDevicesA(NULL, i, &dd, 0) && g_tmonN < 16; i++) {
        if (!(dd.StateFlags & (DISPLAY_DEVICE_ATTACHED_TO_DESKTOP
                             | DISPLAY_DEVICE_ACTIVE))) continue;
        ZeroMemory(&mon, sizeof(mon)); mon.cb = sizeof(mon);
        if (!EnumDisplayDevicesA(dd.DeviceName, 0, &mon, 0)) continue;
        {
            TargetMon *t = &g_tmon[g_tmonN];
            char nm[128];
            memset(t, 0, sizeof(*t));
            strncpy(t->devName, dd.DeviceName, sizeof(t->devName) - 1);
            strncpy(t->monId, mon.DeviceID, sizeof(t->monId) - 1);
              /* 解析真正的枚举实例：类式 DeviceID 在 Enum\ 下不存在，直读必失败 */
              {
                  WCHAR mp[256];
                  if (qdc_target(t->devName, mp, 256, NULL, 0, NULL, NULL))
                      monpath_to_inst(mp, t->instId, sizeof(t->instId));
                  if (!t->instId[0])
                      inst_by_class_index(mon.DeviceKey, mon.DeviceID,
                                          t->instId, sizeof(t->instId));
              }
            t->primary = (dd.StateFlags & DISPLAY_DEVICE_PRIMARY_DEVICE) != 0;
            if (mon.DeviceString[0]) strncpy(nm, mon.DeviceString, 127);
            else strncpy(nm, dd.DeviceString, 127);
            nm[127] = 0;
            /* 优先用 EDID 里的真实型号名：两台同型号的“Generic PnP Monitor”靠这个才分得清 */
            if (t->instId[0]) {
                BYTE eb[512]; DWORD elen = 0; char enm[64];
                if (direct_monitor_edid(t->instId, eb, sizeof(eb), &elen, NULL)
                    && edid_monitor_name(eb, elen, enm, sizeof(enm)))
                    strncpy(nm, enm, 127);
            }
            XSNPRINTF(t->title, sizeof(t->title) / sizeof(TCHAR),
                      _T("%hs%s  (%hs)"), nm,
                      t->primary ? _T(" [主屏]") : _T(""), dd.DeviceName);
            g_tmonN++;
        }
    }
}

static BOOL read_binary(HKEY hKey, const char *value, BYTE *out,
                        DWORD outCap, DWORD *outLen)
{
    DWORD size = outCap, type = 0;
    if (RegQueryValueExA(hKey, value, NULL, &type, out, &size) == ERROR_SUCCESS
        && type == REG_BINARY && size >= 128) {
        *outLen = size; return TRUE;
    }
    return FALSE;
}

static int scan_registry_edid(MonInfo *mons, int *nmon)
{
    HKEY hRoot = NULL, hAd = NULL, hIn = NULL;
    int adIdx, inIdx, examined = 0;

    if (RegOpenKeyExA(HKEY_LOCAL_MACHINE,
                      "SYSTEM\\CurrentControlSet\\Enum\\DISPLAY",
                      0, KEY_READ, &hRoot) != ERROR_SUCCESS)
        return -1;

    for (adIdx = 0; ; adIdx++) {
        char adName[256]; DWORD adLen = sizeof(adName);
        LONG lr = RegEnumKeyExA(hRoot, adIdx, adName, &adLen, NULL, NULL, NULL, NULL);
        if (lr == ERROR_NO_MORE_ITEMS) break;
        if (lr != ERROR_SUCCESS) continue;
        if (RegOpenKeyExA(hRoot, adName, 0, KEY_READ, &hAd) != ERROR_SUCCESS) continue;

        for (inIdx = 0; ; inIdx++) {
            char inName[256]; DWORD inLen = sizeof(inName);
            lr = RegEnumKeyExA(hAd, inIdx, inName, &inLen, NULL, NULL, NULL, NULL);
            if (lr == ERROR_NO_MORE_ITEMS) break;
            if (lr != ERROR_SUCCESS) continue;
            {
                char path[600]; BYTE buf[1024]; DWORD size = 0;
                BOOL got = FALSE; HKEY hSub = NULL, hCtrl = NULL;
                char nm[256]; DWORD nmlen, nmtype;

                _snprintf(path, sizeof(path),
                          "SYSTEM\\CurrentControlSet\\Enum\\DISPLAY\\%s\\%s",
                          adName, inName);
                if (RegOpenKeyExA(HKEY_LOCAL_MACHINE, path, 0, KEY_READ, &hIn) != ERROR_SUCCESS)
                    continue;
                examined++;

                if (RegOpenKeyExA(hIn, "Device Parameters", 0, KEY_READ, &hSub) == ERROR_SUCCESS) {
                    if (read_binary(hSub, "EDID", buf, sizeof(buf), &size)) got = TRUE;
                    RegCloseKey(hSub); hSub = NULL;
                }
                if (!got && read_binary(hIn, "EDID", buf, sizeof(buf), &size)) got = TRUE;

                if (got && *nmon < 16) {
                    BOOL active = FALSE;
                    if (RegOpenKeyExA(hIn, "Control", 0, KEY_READ, &hCtrl) == ERROR_SUCCESS) {
                        char sv[64]; DWORD svlen = sizeof(sv), svtype = 0;
                        if (RegQueryValueExA(hCtrl, "ActiveService", NULL, &svtype,
                                            (BYTE *)sv, &svlen) == ERROR_SUCCESS
                            && svtype == REG_SZ && svlen > 1)
                            active = TRUE;
                        RegCloseKey(hCtrl); hCtrl = NULL;
                    }
                    nm[0] = 0; nmlen = sizeof(nm); nmtype = 0;
                    if (RegQueryValueExA(hIn, "FriendlyName", NULL, &nmtype,
                                        (BYTE *)nm, &nmlen) != ERROR_SUCCESS || nmtype != REG_SZ) {
                        nm[0] = 0; nmlen = sizeof(nm); nmtype = 0;
                        if (RegQueryValueExA(hIn, "DeviceDesc", NULL, &nmtype,
                                            (BYTE *)nm, &nmlen) != ERROR_SUCCESS || nmtype != REG_SZ)
                            nm[0] = 0;
                    }
                    memset(&mons[*nmon], 0, sizeof(MonInfo));
                    memcpy(mons[*nmon].edid, buf, size);
                    mons[*nmon].edidLen = size;
                    strncpy(mons[*nmon].name, nm, sizeof(mons[*nmon].name) - 1);
                    /* 填上枚举实例，使全扫描候选也能参与实例匹配打分 */
                    _snprintf(mons[*nmon].instId, sizeof(mons[*nmon].instId),
                              "DISPLAY\\%s\\%s", adName, inName);
                    mons[*nmon].valid = TRUE;
                    mons[*nmon].active = active;
                    (*nmon)++;
                }
                RegCloseKey(hIn); hIn = NULL;
            }
        }
        RegCloseKey(hAd); hAd = NULL;
    }
    RegCloseKey(hRoot);
    return examined;
}

static BOOL wmi_read_edid(MonInfo *mons, int *nmon)
{
    IWbemLocator *pLoc = NULL;
    IWbemServices *pSvc = NULL;
    IEnumWbemClassObject *pEnum = NULL;
    HRESULT hr;
    BOOL found = FALSE, comInited = FALSE;

    hr = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);
    if (FAILED(hr) && hr != RPC_E_CHANGED_MODE) return FALSE;
    if (SUCCEEDED(hr)) comInited = TRUE;

    CoInitializeSecurity(NULL, -1, NULL, NULL, RPC_C_AUTHN_LEVEL_DEFAULT,
                         RPC_C_IMP_LEVEL_IMPERSONATE, NULL, EOAC_NONE, NULL);

    hr = CoCreateInstance(&CLSID_WbemLocator, NULL, CLSCTX_INPROC_SERVER,
                          &IID_IWbemLocator, (void **)&pLoc);
    if (FAILED(hr)) goto done;
    hr = pLoc->lpVtbl->ConnectServer(pLoc, L"ROOT\\WMI", NULL, NULL, NULL,
                                     0, NULL, NULL, &pSvc);
    if (FAILED(hr)) goto done;
    CoSetProxyBlanket((IUnknown *)pSvc, RPC_C_AUTHN_WINNT, RPC_C_AUTHZ_NONE, NULL,
                      RPC_C_AUTHN_LEVEL_CALL, RPC_C_IMP_LEVEL_IMPERSONATE, NULL, EOAC_NONE);
    hr = pSvc->lpVtbl->ExecQuery(pSvc, L"WQL",
            L"SELECT * FROM WmiMonitorDescriptorMethods",
            WBEM_FLAG_FORWARD_ONLY | WBEM_FLAG_RETURN_IMMEDIATELY, NULL, &pEnum);
    if (FAILED(hr)) goto done;

    for (;;) {
        IWbemClassObject *pObj = NULL; ULONG uret = 0; VARIANT vPath, vInst;
        hr = pEnum->lpVtbl->Next(pEnum, WBEM_INFINITE, 1, &pObj, &uret);
        if (FAILED(hr) || uret == 0) break;
        VariantInit(&vPath); VariantInit(&vInst);
        pObj->lpVtbl->Get(pObj, L"__PATH", 0, &vPath, NULL, NULL);
        pObj->lpVtbl->Get(pObj, L"InstanceName", 0, &vInst, NULL, NULL);

        if (*nmon < 16 && vPath.vt == VT_BSTR) {
            BYTE edid[1024]; DWORD edlen = 0; int b;
            for (b = 0; b < 8; b++) {
                IWbemClassObject *pClass = NULL, *pIn = NULL, *pOut = NULL;
                VARIANT vId, vType, vBlock; HRESULT h2;
                h2 = pSvc->lpVtbl->GetObject(pSvc, L"WmiMonitorDescriptorMethods",
                                             0, NULL, &pClass, NULL);
                if (FAILED(h2)) break;
                h2 = pClass->lpVtbl->SpawnInstance(pClass, 0, &pIn);
                pClass->lpVtbl->Release(pClass);
                if (FAILED(h2)) break;
                VariantInit(&vId); vId.vt = VT_I4; vId.lVal = b;
                pIn->lpVtbl->Put(pIn, L"BlockId", 0, &vId, 0);
                VariantClear(&vId);
                h2 = pSvc->lpVtbl->ExecMethod(pSvc, vPath.bstrVal,
                        L"WmiGetMonitorRawEEdidV1Block", 0, NULL, pIn, &pOut, NULL);
                pIn->lpVtbl->Release(pIn);
                if (FAILED(h2) || pOut == NULL) break;
                VariantInit(&vType); VariantInit(&vBlock);
                pOut->lpVtbl->Get(pOut, L"BlockType", 0, &vType, NULL, NULL);
                pOut->lpVtbl->Get(pOut, L"BlockContent", 0, &vBlock, NULL, NULL);
                if (vType.vt == VT_I4 && vType.lVal == 0) {
                    VariantClear(&vType); VariantClear(&vBlock);
                    pOut->lpVtbl->Release(pOut); break;
                }
                if (vBlock.vt == (VT_ARRAY | VT_UI1) && vBlock.parray) {
                    BYTE *pArr = NULL; LONG lb = 0, ub = 0; DWORD cnt;
                    SafeArrayGetLBound(vBlock.parray, 1, &lb);
                    SafeArrayGetUBound(vBlock.parray, 1, &ub);
                    SafeArrayAccessData(vBlock.parray, (void **)&pArr);
                    cnt = (DWORD)(ub - lb + 1); if (cnt > 128) cnt = 128;
                    if (edlen + cnt <= sizeof(edid)) {
                        memcpy(edid + edlen, pArr, cnt); edlen += cnt;
                    }
                    SafeArrayUnaccessData(vBlock.parray);
                }
                VariantClear(&vType); VariantClear(&vBlock);
                pOut->lpVtbl->Release(pOut);
            }
            if (edlen >= 128) {
                memset(&mons[*nmon], 0, sizeof(MonInfo));
                memcpy(mons[*nmon].edid, edid, edlen);
                mons[*nmon].edidLen = edlen;
                if (vInst.vt == VT_BSTR) {
                    char an[256]; int n2 = WideCharToMultiByte(
                        CP_ACP,0,vInst.bstrVal,-1,an,sizeof(an),NULL,NULL);
                    if (n2 > 0) strncpy(mons[*nmon].instId, an,
                                        sizeof(mons[*nmon].instId) - 1);
                }
                mons[*nmon].valid = TRUE; mons[*nmon].active = TRUE;
                (*nmon)++; found = TRUE;
            }
        }
        VariantClear(&vPath); VariantClear(&vInst);
        pObj->lpVtbl->Release(pObj);
    }
done:
    if (pEnum) pEnum->lpVtbl->Release(pEnum);
    if (pSvc) pSvc->lpVtbl->Release(pSvc);
    if (pLoc) pLoc->lpVtbl->Release(pLoc);
    if (comInited) CoUninitialize();
    return found;
}

/* 只枚举当前存在的显示器，打开硬件键读 Device Parameters\EDID */
static int setupapi_present_edid(MonInfo *mons, int *nmon)
{
    HDEVINFO hdevs; SP_DEVINFO_DATA did;
    int i, present = 0;

    hdevs = SetupDiGetClassDevsA(&GUID_MONITOR_CLASS, NULL, NULL, DIGCF_PRESENT);
    if (hdevs == INVALID_HANDLE_VALUE) return -1;

    for (i = 0; i < 64; i++) {
        HKEY hDev = NULL, hSub = NULL;
        BYTE buf[1024]; DWORD size = 0; BOOL got = FALSE;
        char nm[256]; DWORD nmlen, proptype = 0;

        ZeroMemory(&did, sizeof(did)); did.cbSize = sizeof(did);
        if (!SetupDiEnumDeviceInfo(hdevs, i, &did)) break;
        present++;

        hDev = SetupDiOpenDevRegKey(hdevs, &did, DICS_FLAG_GLOBAL, 0, DIREG_DEV, KEY_READ);
        if (hDev == INVALID_HANDLE_VALUE) continue;

        if (RegOpenKeyExA(hDev, "Device Parameters", 0, KEY_READ, &hSub) == ERROR_SUCCESS) {
            if (read_binary(hSub, "EDID", buf, sizeof(buf), &size)) got = TRUE;
            RegCloseKey(hSub); hSub = NULL;
        }
        if (!got && read_binary(hDev, "EDID", buf, sizeof(buf), &size)) got = TRUE;
        RegCloseKey(hDev);

        if (got && *nmon < 16) {
            size_t nml;
            nm[0] = 0; nmlen = sizeof(nm); proptype = 0;
            if (!SetupDiGetDeviceRegistryPropertyA(hdevs, &did, SPDRP_FRIENDLYNAME,
                    &proptype, (BYTE *)nm, nmlen, NULL)) {
                nm[0] = 0; nmlen = sizeof(nm); proptype = 0;
                if (!SetupDiGetDeviceRegistryPropertyA(hdevs, &did, SPDRP_DEVICEDESC,
                        &proptype, (BYTE *)nm, nmlen, NULL))
                    nm[0] = 0;
            }
            memset(&mons[*nmon], 0, sizeof(MonInfo));
            memcpy(mons[*nmon].edid, buf, size);
            mons[*nmon].edidLen = size;
            {
                char iid[256]; DWORD iidLen = sizeof(iid);
                if (SetupDiGetDeviceInstanceIdA(hdevs, &did, iid, iidLen, NULL))
                    strncpy(mons[*nmon].instId, iid,
                            sizeof(mons[*nmon].instId) - 1);
            }
            nml = strlen(nm);
            if (nml > sizeof(mons[*nmon].name) - 1) nml = sizeof(mons[*nmon].name) - 1;
            memcpy(mons[*nmon].name, nm, nml);
            mons[*nmon].name[nml] = 0;
            mons[*nmon].valid = TRUE; mons[*nmon].active = TRUE;
            (*nmon)++;
        }
    }
    SetupDiDestroyDeviceInfoList(hdevs);
    return present;
}

/* 直接按显示器 PNP 实例 ID 从注册表读 EDID（最直接对应所选显示器） */
static BOOL direct_monitor_edid(const char *monId, BYTE *out, DWORD cap,
                                DWORD *outLen, char *nm)
{
    char path[600]; HKEY hk = NULL; DWORD size = cap, type = 0; BOOL ok = FALSE;
    *outLen = 0; if (nm) nm[0] = 0;

    _snprintf(path, sizeof(path),
              "SYSTEM\\CurrentControlSet\\Enum\\%s\\Device Parameters", monId);
    if (RegOpenKeyExA(HKEY_LOCAL_MACHINE, path, 0, KEY_READ, &hk) == ERROR_SUCCESS) {
        if (RegQueryValueExA(hk, "EDID", NULL, &type, out, &size) == ERROR_SUCCESS
            && type == REG_BINARY && size >= 128) { *outLen = size; ok = TRUE; }
        RegCloseKey(hk); hk = NULL;
    }
    if (!ok) {
        _snprintf(path, sizeof(path),
                  "SYSTEM\\CurrentControlSet\\Enum\\%s", monId);
        if (RegOpenKeyExA(HKEY_LOCAL_MACHINE, path, 0, KEY_READ, &hk) == ERROR_SUCCESS) {
            size = cap; type = 0;
            if (RegQueryValueExA(hk, "EDID", NULL, &type, out, &size) == ERROR_SUCCESS
                && type == REG_BINARY && size >= 128) { *outLen = size; ok = TRUE; }
            if (nm && !nm[0]) {
                char v[256]; DWORD vl = sizeof(v), vt = 0;
                if (RegQueryValueExA(hk, "FriendlyName", NULL, &vt,
                        (BYTE *)v, &vl) == ERROR_SUCCESS && vt == REG_SZ)
                    strncpy(nm, v, 255);
                else { vl = sizeof(v); vt = 0;
                    if (RegQueryValueExA(hk, "DeviceDesc", NULL, &vt,
                            (BYTE *)v, &vl) == ERROR_SUCCESS && vt == REG_SZ) {
                        char *pp = strchr(v, ';');
                        strncpy(nm, pp ? pp + 1 : v, 255); } }
            }
            RegCloseKey(hk);
        }
    }
    return ok;
}

/* EDID 厂商/产品 vs 链路上报标识：链路上报的厂商字序与 EDID 相反，两种都接受 */
static BOOL edid_id_match(DWORD edidMfg, DWORD edidProd, WORD gpuMfg, WORD gpuProd)
{
    WORD m1 = (WORD)edidMfg;
    WORD m2 = (WORD)(((edidMfg & 0xFF) << 8) | ((edidMfg >> 8) & 0xFF));
    if ((WORD)edidProd != gpuProd) return FALSE;
    return (gpuMfg == m1 || gpuMfg == m2) ? TRUE : FALSE;
}

/* ANSI 串里不区分大小写地找宽字符串（链路上报的显示器名） */
static BOOL name_contains(const char *hay, const TCHAR *needle)
{
    char nb[128], hb[256];
    size_t i, j, hn, nn;
    if (!hay || !hay[0] || !needle || !needle[0]) return FALSE;
    if (WideCharToMultiByte(CP_ACP, 0, needle, -1, nb, sizeof(nb), NULL, NULL) <= 0) return FALSE;
    strncpy(hb, hay, sizeof(hb) - 1); hb[sizeof(hb) - 1] = 0;
    for (i = 0; hb[i]; i++) hb[i] = (char)tolower((unsigned char)hb[i]);
    for (i = 0; nb[i]; i++) nb[i] = (char)tolower((unsigned char)nb[i]);
    hn = strlen(hb); nn = strlen(nb);
    if (nn == 0 || nn > hn) return FALSE;
    for (i = 0; i + nn <= hn; i++) {
        for (j = 0; j < nn; j++) if (hb[i + j] != nb[j]) break;
        if (j == nn) return TRUE;
    }
    return FALSE;
}

/* 实例 ID 匹配：先整串，再用最后一段（唯一实例，如 5&..UIDn）做子串匹配 */
static const char *inst_token(const char *id)
{
    const char *p = strrchr(id, '\\');
    return p ? p + 1 : id;
}
static BOOL inst_match(const char *cand, const char *want)
{
    if (!cand || !cand[0]) return FALSE;
    if (_stricmp(cand, want) == 0) return TRUE;
    return strstr(cand, inst_token(want)) != NULL;
}

/* EDID 完整性：块头、实际块数 vs 声明扩展数、各块校验和。
   用于挑选候选时排除“历史残留 / 被截断 / 写坏”的 EDID —— 这是读错显示器最常见的来源。 */
static BOOL edid_header_ok(const BYTE *e, DWORD len)
{
    static const BYTE hdr[8] = { 0x00,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0x00 };
    return (len >= 128 && memcmp(e, hdr, 8) == 0) ? TRUE : FALSE;
}

static void edid_integrity(const BYTE *e, DWORD len, int *blocks, int *declared, int *badCsum)
{
    int b;
    *blocks = (int)(len / 128);
    *declared = (len >= 128) ? (int)e[126] : 0;
    *badCsum = 0;
    for (b = 0; b < *blocks; b++) {
        int k, sum = 0;
        for (k = 0; k < 128; k++) sum += e[b * 128 + k];
        if (sum & 0xFF) (*badCsum)++;
    }
}

/* 候选 EDID 打分：实例匹配 > 与链路上报标识一致 > 与链路上报名称一致 > 含扩展块更长。
   抽成纯函数，便于“读取选择”与“诊断模式”共用同一套判据。 */
static int cand_score(const BYTE *edid, DWORD len, const char *instId, const char *name,
                      const char *wantInst, WORD gMfg, WORD gProd, const TCHAR *gName)
{
    int sc = 0;
    DWORD em, ep;
    int blocks = 0, declared = 0, badCsum = 0;
    if (instId && wantInst && inst_match(instId, wantInst)) sc += 1000;
    /* 该候选自己的实例码与它自己的 EDID 厂商/产品码是否吻合：
       吻合说明这份 EDID 确实来自这台显示器；不吻合基本就是别的屏的 EDID
       （多屏时“高刷模式被过滤掉”就是这么来的）。 */
    if (edid && len >= 128 && instId && instId[0]) {
        if (inst_matches_edid(instId, edid)) sc += 1500;
        else sc -= 400;
    }
    if (len >= 128) {
        em = ((DWORD)edid[8] << 8) | edid[9];
        ep = ((DWORD)edid[11] << 8) | edid[10];
        if (gMfg && edid_id_match(em, ep, gMfg, gProd)) sc += 300;
    }
    if (gName && gName[0] && name_contains(name, gName)) sc += 150;
    /* 完整性：头正确、校验和全对、扩展块齐全的候选优先 */
    if (edid_header_ok(edid, len)) sc += 200;
    if (len >= 128) {
        edid_integrity(edid, len, &blocks, &declared, &badCsum);
        if (badCsum == 0) sc += 250;
        else              sc -= 400 * badCsum;          /* 校验和错：很可能读残了 */
        if (blocks == declared + 1)      sc += 150;     /* 声明几块就有几块 */
        else if (blocks < declared + 1)  sc -= 300;     /* 扩展块被截断 */
    }
    sc += (int)len;
    return sc;
}


static BOOL read_monitor_edid(void)
{
    MonInfo mons[16]; int nmon = 0, i, chosen = -1, attempt;
    TargetMon *tg;
    BYTE direct[1024]; DWORD dlen = 0; char dnm[256] = "";
    int present = 0, examined = 0;
    int afterDirect = 0, afterSetup = 0, afterWmi = 0;

    if (g_tmonN == 0) enumerate_target_monitors();
    if (g_tmonN == 0 || g_tmonSel < 0 || g_tmonSel >= g_tmonN) {
        XSNPRINTF(g_edidDiag, sizeof(g_edidDiag) / sizeof(TCHAR),
                  _T("没有枚举到任何显示器"));
        g_rawLen = 0; return FALSE;
    }
    tg = &g_tmon[g_tmonSel];
    memset(mons, 0, sizeof(mons));
    /* 目标实例：优先解析出的枚举实例，退路才用类式 ID */
    const char *wantInst = tg->instId[0] ? tg->instId : tg->monId;
    WORD gMfg = 0, gProd = 0;
    TCHAR gName[80];
    gName[0] = 0;
    if (!g_edidFile[0]) edid_gpu_ids(&gMfg, &gProd, gName, 80);
    /* 通道0：直接按所选显示器实例 ID 读注册表（热插拔后可能需要短暂等待，重试 3 次） */
    for (attempt = 0; attempt < 3; attempt++) {
        if (direct_monitor_edid(wantInst, direct, sizeof(direct), &dlen, dnm)) break;
        Sleep(250);
    }
    if (dlen) {
        memset(&mons[nmon], 0, sizeof(MonInfo));
        memcpy(mons[nmon].edid, direct, dlen); mons[nmon].edidLen = dlen;
        strncpy(mons[nmon].instId, tg->monId, sizeof(mons[nmon].instId) - 1);
        strncpy(mons[nmon].name, dnm, sizeof(mons[nmon].name) - 1);
        mons[nmon].valid = TRUE; mons[nmon].active = TRUE; nmon++;
    }
    afterDirect = nmon;

    /* 通道1：SetupAPI 在位设备 + WMI（常给出含扩展块的完整 EDID） */
    present = setupapi_present_edid(mons, &nmon);
    afterSetup = nmon;
    wmi_read_edid(mons, &nmon);
    afterWmi = nmon;
    /* 候选太少再注册表全扫描兜底 */
    if (nmon <= 1) examined = scan_registry_edid(mons, &nmon);

    /* 记录同一显示器各路来源，供报告核对“是否读错显示器 / 是否被截断” */
    g_srcN = 0; g_srcConsistent = TRUE; g_srcChosen[0] = 0;
    {
        int firstBlk = -1;
        for (i = 0; i < nmon && g_srcN < 10; i++) {
            BOOL mine = inst_match(mons[i].instId, wantInst);
            const TCHAR *ch;
            EdidSource *S;
            if (!mine && i != 0) continue;
            if (i < afterDirect)       ch = _T("注册表直读（所选实例）");
            else if (i < afterSetup)   ch = _T("SetupAPI（在位显示器）");
            else if (i < afterWmi)     ch = _T("WMI WmiMonitorDescriptorMethods");
            else                       ch = _T("注册表全扫描");
            S = &g_src[g_srcN];
            memset(S, 0, sizeof(*S));
            XSNPRINTF(S->note, sizeof(S->note) / sizeof(TCHAR), _T("%s · %hs"),
                      ch, mons[i].instId[0] ? mons[i].instId : "?");
            S->len = mons[i].edidLen;
            if (mons[i].edidLen >= 128) {
                memcpy(S->blk0, mons[i].edid, 128);
                S->hasBlk0 = TRUE;
                if (firstBlk < 0) firstBlk = g_srcN;
                else if (memcmp(g_src[firstBlk].blk0, S->blk0, 128) != 0) g_srcConsistent = FALSE;
            }
            g_srcN++;
        }
    }

    /* 选择 EDID：实例匹配 > 与链路上报的标识/名称一致 > 含扩展块更长。
       注意：旧版“无实例匹配就取最长”在换过显示器后会拿到历史残留 EDID。 */
    {
        int bestScore = -1, matched = 0;
        for (i = 0; i < nmon; i++) {
            int sc = cand_score(mons[i].edid, mons[i].edidLen, mons[i].instId, mons[i].name,
                                wantInst, gMfg, gProd, gName);
            if (i == 0 && dlen && !inst_match(mons[i].instId, wantInst)) sc += 1000;
            if (sc > bestScore) { bestScore = sc; chosen = i; }
        }
        if (chosen >= 0) {
            DWORD em = 0, ep = 0;
            BOOL idOk = FALSE;
            if (mons[chosen].edidLen >= 128) {
                em = ((DWORD)mons[chosen].edid[8] << 8) | mons[chosen].edid[9];
                ep = ((DWORD)mons[chosen].edid[11] << 8) | mons[chosen].edid[10];
                idOk = gMfg && edid_id_match(em, ep, gMfg, gProd);
            }
            matched = inst_match(mons[chosen].instId, wantInst) || (chosen == 0 && dlen)
                      || idOk || (gName[0] && name_contains(mons[chosen].name, gName));
            g_edidSuspect = matched ? FALSE : TRUE;
        }
    }

    if (chosen < 0) {
        XSNPRINTF(g_edidDiag, sizeof(g_edidDiag) / sizeof(TCHAR),
            _T("该显示器未读到 EDID（SetupAPI %s，WMI 未读到，注册表扫描 %d）"),
            present < 0 ? _T("枚举失败") : _T("在位但无 EDID"), examined);
        g_rawLen = 0;
        return FALSE;
    }

    /* 记录最终采用的来源（附完整性提示：校验和错 / 扩展块被截断） */
    {
        const TCHAR *ch = (chosen < afterDirect) ? _T("注册表直读（所选实例）")
                       : (chosen < afterSetup) ? _T("SetupAPI（在位显示器）")
                       : (chosen < afterWmi)   ? _T("WMI WmiMonitorDescriptorMethods")
                                               : _T("注册表全扫描");
        int blk = 0, decl = 0, bad = 0;
        const TCHAR *warn = _T("");
        if (mons[chosen].edidLen >= 128) {
            edid_integrity(mons[chosen].edid, mons[chosen].edidLen, &blk, &decl, &bad);
            if (bad > 0)                 warn = _T(" · ⚠ 校验和错误");
            else if (blk < decl + 1)     warn = _T(" · ⚠ 扩展块被截断");
            else if (!edid_header_ok(mons[chosen].edid, mons[chosen].edidLen))
                                         warn = _T(" · ⚠ 块头不合法");
        }
        XSNPRINTF(g_srcChosen, sizeof(g_srcChosen) / sizeof(TCHAR),
                  _T("%s · %hs · %lu 字节%s"), ch,
                  mons[chosen].instId[0] ? mons[chosen].instId : "?",
                  (unsigned long)mons[chosen].edidLen, warn);
    }

    /* 保存原始 EDID 供导出 / 校验 */
    g_rawLen = 0;
    if (mons[chosen].edidLen <= sizeof(g_rawEdid)) {
        memcpy(g_rawEdid, mons[chosen].edid, mons[chosen].edidLen);
        g_rawLen = mons[chosen].edidLen;
    }

    /* 命令行给了 EDID 文件时，优先校验文件内容 */
    if (g_edidFile[0]) edid_load_file(g_edidFile);

    g_edidCount = 0; g_monitorName[0] = 0;
    parse_edid(mons[chosen].edid, mons[chosen].edidLen);
    if (g_monitorName[0] == 0) {
        const char *use = mons[chosen].name[0] ? mons[chosen].name : NULL;
        if (use)
            XSNPRINTF(g_monitorName, sizeof(g_monitorName) / sizeof(TCHAR),
                      _T("%hs"), use);
    }
    return g_edidCount > 0;
}

/* 导出当前显示器原始 EDID 到文件，便于精确分析 */
static void export_edid(HWND hwnd)
{
    TCHAR path[MAX_PATH]; HANDLE hf; DWORD written = 0;

    if (g_rawLen == 0) {
        if (!g_quietExport) MessageBox(hwnd, _T("当前没有可导出的 EDID，请先点“重新读取 EDID”。"),
                   _T("导出 EDID"), MB_OK | MB_ICONINFORMATION);
        return;
    }
    if (GetModuleFileName(NULL, path, MAX_PATH)) {
        TCHAR *slash = _tcsrchr(path, _T('\\'));
        if (slash) _tcscpy(slash + 1, _T("monitor_edid.bin"));
        else _tcscpy(path, _T("monitor_edid.bin"));
    } else {
        if (!GetTempPath(MAX_PATH, path)) return;
        _tcscpy(path, _T("monitor_edid.bin"));
    }

    hf = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                    FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) {
        if (!GetTempPath(MAX_PATH, path)) return;
        _tcscat(path, _T("monitor_edid.bin"));
        hf = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                        FILE_ATTRIBUTE_NORMAL, NULL);
        if (hf == INVALID_HANDLE_VALUE) {
            if (!g_quietExport) MessageBox(hwnd, _T("无法写入 EDID 文件。"),
                       _T("导出 EDID"), MB_OK | MB_ICONWARNING);
            return;
        }
    }
    WriteFile(hf, g_rawEdid, g_rawLen, &written, NULL);
    CloseHandle(hf);

    {
        TCHAR msg[600];
        XSNPRINTF(msg, sizeof(msg) / sizeof(TCHAR),
            _T("已导出 %lu 字节原始 EDID 到：\n\n%s\n\n可用十六进制工具逐字节核对。"),
            (unsigned long)g_rawLen, path);
        if (!g_quietExport) MessageBox(hwnd, msg, _T("导出 EDID"), MB_OK | MB_ICONINFORMATION);
    }
}

/* EDID 集合是否包含，刷新率 ±1Hz 容差 */
static BOOL edid_contains(DWORD w, DWORD h, DWORD freq)
{
    int k;
    for (k = 0; k < g_edidCount; k++) {
        if (g_edid[k].w == w && g_edid[k].h == h) {
            long d = (long)g_edid[k].freq - (long)freq;
            if (d < 0) d = -d;
            if (d <= 1) return TRUE;
        }
    }
    return FALSE;
}

/* 返回某模式在 EDID 中的来源标记（0=未在 EDID） */
static char edid_source(DWORD w, DWORD h, DWORD freq)
{
    int k;
    for (k = 0; k < g_edidCount; k++)
        if (g_edid[k].w == w && g_edid[k].h == h) {
            long d = (long)g_edid[k].freq - (long)freq;
            if (d < 0) d = -d;
            if (d <= 1) return g_edid[k].src;
        }
    return 0;
}

/* 列表「EDID来源」列的短标签：列宽只有 68px（文字可用约 56px），
   edid_src_label() 的“已建立时序/基块详细DTD/DisplayID-VII”放不下会被截成省略号。
   报告里仍用 edid_src_label() 的完整说法，两处各取所需。 */
static const TCHAR *edid_src_short(char s)
{
    switch (s) {
    case 'E': return _T("已建立");
    case 'S': return _T("标准");
    case 'D': return _T("基块DTD");
    case 'V': return _T("CTA VIC");
    case 'T': return _T("CTA DTD");
    case 'I': return _T("DID-I");
    case '7': return _T("DID-VII");
    case 'F': return _T("DID公式");
    }
    return _T("未声明");
}

static const TCHAR *edid_src_label(char s)
{
    switch (s) {
    case 'E': return _T("已建立时序");
    case 'S': return _T("标准时序");
    case 'D': return _T("基块详细DTD");
    case 'V': return _T("CTA VIC");
    case 'T': return _T("CTA详细DTD");
    case 'I': return _T("DisplayID-I");
    case '7': return _T("DisplayID-VII");
    case 'F': return _T("DisplayID公式");
    }
    return _T("未声明");
}
static const char *sel_dev(void)
{
    if (g_tmonSel >= 0 && g_tmonSel < g_tmonN) return g_tmon[g_tmonSel].devName;
    return NULL;
}

static void enum_modes(void)
{
    DEVMODEA dm; int i; const char *dev = sel_dev();
    g_allCount = 0;
    ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
    for (i = 0; EnumDisplaySettingsA(dev, i, &dm); i++) {
        Mode m; int k, found = -1;
        if (dm.dmBitsPerPel != 32) continue;
        if (dm.dmDisplayFrequency == 0) continue;
        m.w = dm.dmPelsWidth; m.h = dm.dmPelsHeight;
        m.freq = dm.dmDisplayFrequency;
        m.interlaced = (dm.dmDisplayFlags & DM_INTERLACED) ? TRUE : FALSE;
        /* 只合并“完全相同”的重复枚举（Windows 会把同一时序重复报 2~3 次，
           这台机器实测 493 条里只有 185 条是唯一的）。
           以前用 freq±1 判重，会顺手把 59/60、119/120 也并掉 —— 那是两个
           真实不同的时序（119 是精确值，120 是驱动凑的），合并后列表里就少了
           一行，循环也少测一个模式。现在保留，并在列表里标注“近似”。 */
        for (k = 0; k < g_allCount; k++)
            if (g_all[k].w == m.w && g_all[k].h == m.h &&
                g_all[k].freq == m.freq && g_all[k].interlaced == m.interlaced) {
                found = k; break;
            }
        if (found >= 0) continue;
        if (g_allCount < MAX_MODES) g_all[g_allCount++] = m;
    }
    qsort(g_all, g_allCount, sizeof(Mode), cmp_mode);

    /* 标出“只差 1Hz”的相邻时序（59/60、119/120）。它们在系统里是两条独立的
       模式，但很容易被误当成重复。标一下，免得以为列表出错了。 */
    {
        int a, b;
        for (a = 0; a < g_allCount; a++) {
            g_all[a].nearDup = FALSE;
            for (b = 0; b < g_allCount; b++) {
                if (a == b) continue;
                if (g_all[a].w != g_all[b].w || g_all[a].h != g_all[b].h) continue;
                if (g_all[a].interlaced != g_all[b].interlaced) continue;
                if (g_all[a].freq + 1 == g_all[b].freq || g_all[b].freq + 1 == g_all[a].freq) {
                    g_all[a].nearDup = TRUE; break;
                }
            }
        }
    }

    ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
    if (EnumDisplaySettingsA(dev, ENUM_CURRENT_SETTINGS, &dm)) {
        g_origW = dm.dmPelsWidth; g_origH = dm.dmPelsHeight;
        g_origFreq = dm.dmDisplayFrequency; g_origBpp = dm.dmBitsPerPel;
        g_hasOrig = TRUE;
    }
}

static void apply_filter(void)
{
    BOOL onlyEdid = g_edidOk && g_edidFilter;
    int i;
    g_edidEmpty = FALSE; g_nmodes = 0;
    for (i = 0; i < g_allCount; i++) {
        if (onlyEdid && !edid_contains(g_all[i].w, g_all[i].h, g_all[i].freq)) continue;
        g_modes[g_nmodes++] = g_all[i];
    }
    if (onlyEdid && g_nmodes == 0) {
        for (i = 0; i < g_allCount; i++) g_modes[g_nmodes++] = g_all[i];
        g_edidEmpty = TRUE;
    }
    /* 「位深展开」已移除：Windows 没有可靠的公开接口真正把链路切到 10bit
       （HDR/高级颜色开关会连带改亮度色域，不能拿来凑位深），
       所以列表只保留真实的时序，不再拆 8bit/10bit 两行。 */
    for (i = 0; i < g_nmodes; i++) g_modes[i].fmt = -1;
}

static BOOL mode_is_current(int idx)
{
    DEVMODEA dm;
    ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
    if (!EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &dm)) return FALSE;
    if (!(dm.dmBitsPerPel == 32
        && dm.dmPelsWidth == g_modes[idx].w
        && dm.dmPelsHeight == g_modes[idx].h
        && dm.dmDisplayFrequency == g_modes[idx].freq)) return FALSE;
    return TRUE;
}

/* 读取“活动信号模式”：GPU 真正发给显示器的目标时序（桌面被缩放时可能与桌面
   分辨率不同）。通过 QueryDisplayConfig 取当前活动路径的 TARGET 信号。 */
#ifndef QDC_ONLY_ACTIVE_PATHS
#define QDC_ONLY_ACTIVE_PATHS 0x00000002
#endif
#ifndef QDC_VIRTUAL_MODE_AWARE
#define QDC_VIRTUAL_MODE_AWARE 0x00000010
#endif

/* sel_dev() 的宽字符版本（把 \\.\DISPLAYn 转成 TCHAR） */
static const TCHAR *sel_dev_t(void)
{
    static TCHAR buf[64];
    const char *d = sel_dev();
    buf[0] = 0;
    if (d) MultiByteToWideChar(CP_ACP, 0, d, -1, buf, 64);
    return buf;
}

static BOOL get_active_signal(DWORD *aw, DWORD *ah, DWORD *ar, double *pclkMHz, int *tech)
{
    const char *dev = sel_dev();
    WCHAR devW[32] = {0};
    const DWORD flagsArr[4] = {
        QDC_DATABASE_CURRENT,
        QDC_DATABASE_CURRENT | QDC_VIRTUAL_MODE_AWARE,
        QDC_ONLY_ACTIVE_PATHS,
        QDC_ONLY_ACTIVE_PATHS | QDC_VIRTUAL_MODE_AWARE };
    int fi;
    if (dev) MultiByteToWideChar(CP_ACP, 0, dev, -1, devW, 32);
    *aw = *ah = *ar = 0; *pclkMHz = 0; if (tech) *tech = -1;

    for (fi = 0; fi < 4; fi++) {
        UINT32 np = 0, nm = 0, i;
        DISPLAYCONFIG_PATH_INFO *paths; DISPLAYCONFIG_MODE_INFO *modes;
        if (GetDisplayConfigBufferSizes(flagsArr[fi], &np, &nm) != 0) continue;
        paths = (DISPLAYCONFIG_PATH_INFO *)calloc(np, sizeof(*paths));
        modes = (DISPLAYCONFIG_MODE_INFO *)calloc(nm, sizeof(*modes));
        if (paths && modes
            && QueryDisplayConfig(flagsArr[fi], &np, paths, &nm, modes, NULL) == 0) {
            for (i = 0; i < np; i++) {
                DISPLAYCONFIG_PATH_INFO *p = &paths[i];
                DISPLAYCONFIG_SOURCE_DEVICE_NAME sn;
                DISPLAYCONFIG_MODE_INFO *mi;
                const DISPLAYCONFIG_VIDEO_SIGNAL_INFO *s;
                if (!(p->flags & DISPLAYCONFIG_PATH_ACTIVE)) continue;
                ZeroMemory(&sn, sizeof(sn));
                sn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_SOURCE_NAME;
                sn.header.size = sizeof(sn);
                sn.header.adapterId = p->sourceInfo.adapterId;
                sn.header.id = p->sourceInfo.id;
                if (DisplayConfigGetDeviceInfo(&sn.header) != 0) continue;
                if (devW[0] && _wcsicmp(sn.viewGdiDeviceName, devW) != 0) continue;
                if (p->targetInfo.modeInfoIdx == DISPLAYCONFIG_PATH_MODE_IDX_INVALID)
                    continue;
                mi = &modes[p->targetInfo.modeInfoIdx];
                if (mi->infoType != DISPLAYCONFIG_MODE_INFO_TYPE_TARGET) continue;
                s = &mi->targetMode.targetVideoSignalInfo;
                if (s->activeSize.cx == 0 || s->activeSize.cy == 0) continue;
                *aw = s->activeSize.cx; *ah = s->activeSize.cy;
                if (tech) *tech = (int)p->targetInfo.outputTechnology;
                *pclkMHz = (double)s->pixelRate / 1000000.0;
                if (s->vSyncFreq.Denominator)
                    *ar = (DWORD)((double)s->vSyncFreq.Numerator
                                  / (double)s->vSyncFreq.Denominator + 0.5);
                free(paths); free(modes);
                return TRUE;
            }
        }
        free(paths); free(modes);
    }

    /* 兜底：EnumDisplaySettings 当前活动模式（无像素时钟） */
    {
        DEVMODEA dm;
        ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
        if (EnumDisplaySettingsA(dev, ENUM_CURRENT_SETTINGS, &dm)) {
            *aw = dm.dmPelsWidth; *ah = dm.dmPelsHeight;
            *ar = dm.dmDisplayFrequency;
            return *aw > 0;
        }
    }
    return FALSE;
}

/* ==================================================================== */
/*  覆盖率统计：每组 timing 被切到的次数                                 */
/* ==================================================================== */

static BOOL row_checked(int i)
{
    LVITEM li; ZeroMemory(&li, sizeof(li));
    li.mask = LVIF_STATE; li.iItem = i; li.stateMask = LVIS_STATEIMAGEMASK;
    if (!ListView_GetItem(g_list, &li)) return FALSE;
    return (((li.state >> 12) & 3) == 2);
}

static HitRec *hit_find(DWORD w, DWORD h, DWORD f, int fmt, BOOL create)
{
    int i;
    for (i = 0; i < g_hitN; i++)
        if (g_hits[i].w == w && g_hits[i].h == h && g_hits[i].f == f
            && g_hits[i].fmt == fmt)
            return &g_hits[i];
    if (create && g_hitN < MAX_MODES) {
        HitRec *r = &g_hits[g_hitN++];
        ZeroMemory(r, sizeof(*r));
        r->w = w; r->h = h; r->f = f; r->fmt = fmt;
        return r;
    }
    return NULL;
}

/* 按列表项取记录（格式维度一并参与键值，8bit/10bit 两行不会串） */
static HitRec *hit_of(int listIdx, BOOL create)
{
    if (listIdx < 0 || listIdx >= g_nmodes) return NULL;
    return hit_find(g_modes[listIdx].w, g_modes[listIdx].h, g_modes[listIdx].freq,
                    g_modes[listIdx].fmt, create);
}

/* 记一次切换结果。APPLY_SKIP（本来就在这个模式）单独计数，
   不再混进“累计切换”——否则 ping-pong 策略的端点每轮都会虚增一次。 */
static void hit_add_result(int listIdx, int res)
{
    HitRec *r = hit_of(listIdx, TRUE);
    if (!r) return;
    r->tried = 1;
    r->res = res;
    r->code = g_lastApplyCode;
    r->aw = g_lastAw; r->ah = g_lastAh; r->af = g_lastAf;
    if (res == APPLY_SKIP) { r->skip++; return; }
    r->hits++;
    g_statSwitches++;
    if (!apply_ok(res)) { r->fail++; g_statFail++; }
}

static DWORD hit_fail_mode(int listIdx)
{
    HitRec *r = hit_of(listIdx, FALSE);
    return r ? r->fail : 0;
}

static DWORD hit_count_mode(int listIdx)
{
    HitRec *r = hit_of(listIdx, FALSE);
    return r ? r->hits : 0;
}

static void hits_reset(void) { g_hitN = 0; }

/* ==================== 切换日志 ====================
   现场做测试记录时，光有“成功 N 次失败 M 次”没法交付：还得写清
   每一轮切到哪、实际生效成什么、为什么失败。这里把每次切换记下来，
   一键导出 CSV 就能直接贴进测试报告。 */
#define APPLY_LOG_MAX 20000
typedef struct {
    DWORD tick;          /* 相对开始时刻（秒） */
    DWORD w, h, f;       /* 目标时序 */
    int   res;           /* APPLY_* */
    LONG  code;          /* 原始返回码 */
    DWORD aw, ah, af;    /* 实际生效 */
} ApplyLog;
static ApplyLog g_alog[APPLY_LOG_MAX];
static int      g_alogN = 0;
static DWORD    g_alogT0 = 0;

static void apply_log_reset(void)
{
    g_alogN = 0;
    g_alogT0 = GetTickCount();
}

static void apply_log_add(int listIdx, int res)
{
    ApplyLog *a;
    if (listIdx < 0 || listIdx >= g_nmodes) return;
    if (g_alogN >= APPLY_LOG_MAX) return;
    a = &g_alog[g_alogN++];
    a->tick = g_alogT0 ? (GetTickCount() - g_alogT0) / 1000u : 0;
    a->w = g_modes[listIdx].w;
    a->h = g_modes[listIdx].h;
    a->f = g_modes[listIdx].freq;
    a->res = res;
    a->code = g_lastApplyCode;
    a->aw = g_lastAw; a->ah = g_lastAh; a->af = g_lastAf;
}

static const TCHAR *apply_res_name(int res)
{
    switch (res) {
    case APPLY_OK:       return _T("\u6210\u529f");
    case APPLY_SKIP:     return _T("\u8df3\u8fc7(\u5df2\u5728\u8be5\u6a21\u5f0f)");
    case APPLY_REJECT:   return _T("\u88ab\u62d2\u7edd");
    case APPLY_MISMATCH: return _T("\u672a\u5230\u4f4d");
    default:             return _T("?");
    }
}

/* 导出切换日志 CSV。现场做测试记录时，光有“成功 N 次失败 M 次”没法交付：
   还得写清每一轮切到哪、实际生效成什么、为什么失败。 */
static void export_apply_log(HWND hwnd)
{
    TCHAR path[MAX_PATH], dir[MAX_PATH];
    HANDLE hf;
    DWORD wr = 0;
    int i;
    char buf[2048];
    int len;
    SYSTEMTIME st;

    if (g_alogN <= 0) {
        MessageBox(hwnd,
                   _T("\u8fd8\u6ca1\u6709\u5207\u6362\u8bb0\u5f55\u3002\n\n")
                   _T("\u5148\u8dd1\u4e00\u8f6e\u5faa\u73af\uff0c\u6216\u53cc\u51fb\u51e0\u4e2a\u6a21\u5f0f\uff0c\u518d\u5bfc\u51fa\u3002"),
                   _T("\u5bfc\u51fa\u5207\u6362\u65e5\u5fd7"), MB_OK | MB_ICONINFORMATION);
        return;
    }
    config_dir(dir, MAX_PATH);
    GetLocalTime(&st);
    XSNPRINTF(path, MAX_PATH,
              _T("%s\u5207\u6362\u65e5\u5fd7_%04d%02d%02d_%02d%02d%02d.csv"),
              dir, st.wYear, st.wMonth, st.wDay, st.wHour, st.wMinute, st.wSecond);

    hf = CreateFileW(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                     FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) {
        MessageBox(hwnd, _T("\u65e0\u6cd5\u521b\u5efa\u65e5\u5fd7\u6587\u4ef6\uff08\u76ee\u5f55\u4e0d\u53ef\u5199\uff09\u3002"),
                   _T("\u5bfc\u51fa\u5207\u6362\u65e5\u5fd7"), MB_OK | MB_ICONWARNING);
        return;
    }
    /* UTF-8 BOM：Excel 双击打开不乱码 */
    buf[0] = (char)0xEF; buf[1] = (char)0xBB; buf[2] = (char)0xBF;
    len = 3;
    len += _snprintf(buf + len, sizeof(buf) - len - 1,
        "\u5e8f\u53f7,\u65f6\u95f4(\u79d2),\u76ee\u6807\u65f6\u5e8f,\u7ed3\u679c,\u5b9e\u9645\u751f\u6548,\u539f\u59cb\u8fd4\u56de\u7801\r\n");
    if (len < 3) len = 3;
    WriteFile(hf, buf, (DWORD)len, &wr, NULL);

    for (i = 0; i < g_alogN; i++) {
        const ApplyLog *a = &g_alog[i];
        const TCHAR *res = apply_res_name(a->res);
        char resA[80] = "", eff[48] = "", code[24] = "";
        WideCharToMultiByte(CP_UTF8, 0, res, -1, resA, sizeof(resA) - 1, NULL, NULL);
        if (a->aw && a->ah)
            _snprintf(eff, sizeof(eff) - 1, "%lux%lu@%luHz",
                      (unsigned long)a->aw, (unsigned long)a->ah, (unsigned long)a->af);
        if (a->code) _snprintf(code, sizeof(code) - 1, "0x%08lX", (unsigned long)a->code);
        len = _snprintf(buf, sizeof(buf) - 1,
                        "%d,%lu,%lux%lu@%luHz,%s,%s,%s\r\n",
                        i + 1, (unsigned long)a->tick,
                        (unsigned long)a->w, (unsigned long)a->h, (unsigned long)a->f,
                        resA, eff, code);
        if (len > 0) WriteFile(hf, buf, (DWORD)len, &wr, NULL);
    }
    CloseHandle(hf);
    {
        TCHAR msg[MAX_PATH + 200];
        XSNPRINTF(msg, MAX_PATH + 200,
                  _T("\u5df2\u5bfc\u51fa %d \u6761\u5207\u6362\u8bb0\u5f55\uff1a\n\n%s\n\n")
                  _T("UTF-8 \u7f16\u7801\uff0cExcel \u53ef\u76f4\u63a5\u53cc\u51fb\u6253\u5f00\u3002"),
                  g_alogN, path);
        MessageBox(hwnd, msg, _T("\u5bfc\u51fa\u5207\u6362\u65e5\u5fd7"), MB_OK | MB_ICONINFORMATION);
    }
}

/* 覆盖率：已覆盖组数 / 目标组数 */
static void coverage_stats(int *cov, int *tot)
{
    int i, c = 0, t = 0;
    if (g_covN > 0) {
        for (i = 0; i < g_covN; i++) {
            HitRec *r = hit_find(g_cov[i].w, g_cov[i].h, g_cov[i].f, g_cov[i].fmt, FALSE);
            t++;
            if (r && r->hits > 0) c++;
        }
    } else {
        for (i = 0; i < g_nmodes; i++)
            if (row_checked(i)) { t++; if (hit_count_mode(i) > 0) c++; }
    }
    *cov = c; *tot = t;
}

/* ==================================================================== */
/*  循环策略                                                             */
/* ==================================================================== */

static const TCHAR *strat_name(int s)
{
    switch (s) {
    case STRAT_SHUFFLE:  return _T("随机打乱");
    case STRAT_PINGPONG: return _T("往返 ping-pong");
    case STRAT_BURST:    return _T("极限高刷重点轰炸");
    }
    return _T("顺序");
}

static void shuffle_ints(int *a, int n)
{
    int i;
    for (i = n - 1; i > 0; i--) {
        int j = rand() % (i + 1);
        int t = a[i]; a[i] = a[j]; a[j] = t;
    }
}

/* 构建当前策略的“计划序列”（元素 = g_loopOrder 内的位置） */
static void build_plan(void)
{
    int i, n = g_loopCount;
    g_planN = 0; g_planPos = 0;
    g_focusN = 0; g_restN = 0; g_restPos = 0;
    g_passCount = 0;
    memset(g_passSeen, 0, sizeof(g_passSeen));
    if (n <= 0) return;

    switch (g_strategy) {
    case STRAT_SHUFFLE:
        for (i = 0; i < n; i++) g_plan[g_planN++] = i;
        shuffle_ints(g_plan, g_planN);
        break;
    case STRAT_PINGPONG:
        for (i = 0; i < n; i++) g_plan[g_planN++] = i;
        for (i = n - 2; i >= 1; i--) g_plan[g_planN++] = i;
        break;
    case STRAT_BURST: {
        int cnt = (n + 3) / 4, taken[MAX_MODES];
        if (cnt < 1) cnt = 1;
        if (cnt > 8) cnt = 8;
        if (cnt > n) cnt = n;
        memset(taken, 0, sizeof(taken));
        for (i = 0; i < cnt; i++) {
            int best = -1, k;
            for (k = 0; k < n; k++) {
                if (taken[k]) continue;
                if (best < 0) { best = k; continue; }
                if (g_modes[g_loopOrder[k]].freq > g_modes[g_loopOrder[best]].freq)
                    best = k;
            }
            if (best < 0) break;
            taken[best] = 1;
            g_focus[g_focusN++] = best;
        }
        for (i = 0; i < n; i++) if (!taken[i]) g_rest[g_restN++] = i;
        shuffle_ints(g_rest, g_restN);
        break; }
    default:
        for (i = 0; i < n; i++) g_plan[g_planN++] = i;
        break;
    }
}

/* 取下一个位置；顺手维护“完整循环”计数 */
static int next_plan_pos(void)
{
    if (g_loopCount <= 0) return 0;

    if (g_strategy == STRAT_BURST) {
        int k;
        if (g_focusN > 0 && (rand() % 10) < 8)
            k = g_focus[rand() % g_focusN];
        else if (g_restN > 0) {
            k = g_rest[g_restPos++];
            if (g_restPos >= g_restN) { g_restPos = 0; shuffle_ints(g_rest, g_restN); }
        } else
            k = g_focus[rand() % g_focusN];
        if (k < 0 || k >= g_loopCount) k = 0;
        if (!g_passSeen[k]) {
            g_passSeen[k] = 1; g_passCount++;
            if (g_passCount >= g_loopCount) {
                g_statCycles++;
                g_passCount = 0;
                memset(g_passSeen, 0, sizeof(g_passSeen));
            }
        }
        return k;
    }

    if (g_planN <= 0) return 0;
    if (g_planPos >= g_planN) {
        g_planPos = 0;
        g_statCycles++;
        if (g_strategy == STRAT_SHUFFLE) shuffle_ints(g_plan, g_planN);
    }
    return g_plan[g_planPos++];
}

/* ==================================================================== */
/*  EDID 一致性检查                                                      */
/* ==================================================================== */

typedef struct { TCHAR *p; size_t cap, len; } SB;

static void sb_init(SB *s, TCHAR *buf, size_t cap)
{
    s->p = buf; s->cap = cap; s->len = 0;
    if (cap) buf[0] = 0;
}

static void sb_addf(SB *s, const TCHAR *fmt, ...)
{
    TCHAR tmp[1024]; va_list ap; int n;
    if (!s->cap || s->len + 1 >= s->cap) return;
    va_start(ap, fmt);
    n = _vsnwprintf(tmp, 1023, fmt, ap);
    va_end(ap);
    tmp[1023] = 0;
    if (n < 0) n = (int)_tcslen(tmp);
    if (s->len + (size_t)n >= s->cap) n = (int)(s->cap - s->len - 1);
    memcpy(s->p + s->len, tmp, (size_t)n * sizeof(TCHAR));
    s->len += (size_t)n;
    s->p[s->len] = 0;
}


static void mfg_name(const BYTE *e, TCHAR *out, int cch)
{
    WORD v = (WORD)((e[8] << 8) | e[9]);
    int a = (v >> 10) & 0x1F, b = (v >> 5) & 0x1F, c = v & 0x1F;
    if (a == 0 || b == 0 || c == 0) { XSNPRINTF(out, cch, _T("未知")); return; }
    XSNPRINTF(out, cch, _T("%c%c%c"), a + 'A' - 1, b + 'A' - 1, c + 'A' - 1);
}

static BOOL sys_has_mode(DWORD w, DWORD h, DWORD f)
{
    int i;
    for (i = 0; i < g_allCount; i++)
        if (g_all[i].w == w && g_all[i].h == h && g_all[i].freq == f) return TRUE;
    return FALSE;
}
static BOOL sys_has_res(DWORD w, DWORD h)
{
    int i;
    for (i = 0; i < g_allCount; i++)
        if (g_all[i].w == w && g_all[i].h == h) return TRUE;
    return FALSE;
}

/* ==================================================================== */
/*  EDID 校验实现                                                        */
/*  规则编号与参考口径对齐：EDID-001..045 为结构 / 一致性硬规则；         */
/*  EDID-051..056 为本工具增加的读取来源、GPU 标识与系统对照增强项。      */
/* ==================================================================== */

static const TCHAR *sev_name(int s)
{
    return (s == SEV_ERR) ? _T("错误") : (s == SEV_WARN) ? _T("警告") : _T("提示");
}
static const TCHAR *sev_mark(int s)
{
    return (s == SEV_ERR) ? _T("\u2718") : (s == SEV_WARN) ? _T("\u26a0") : _T("\u2139");
}

static void add_finding(int sev, const TCHAR *code, const TCHAR *where,
                        const TCHAR *hint, const TCHAR *fmt, ...)
{
    Finding *f; va_list ap;
    if (g_findQuiet || g_findN >= MAX_FIND) return;
    f = &g_find[g_findN++];
    memset(f, 0, sizeof(*f));
    XSNPRINTF(f->code, 16, _T("%s"), code);
    f->sev = sev;
    if (where) XSNPRINTF(f->where, 80, _T("%s"), where);
    if (hint) XSNPRINTF(f->hint, 300, _T("%s"), hint);
    va_start(ap, fmt);
    _vsnwprintf(f->msg, 339, fmt, ap);
    va_end(ap);
    f->msg[339] = 0;
    if (g_findQuiet) return;
    if (sev == SEV_ERR) g_ep.nErr++;
    else if (sev == SEV_WARN) g_ep.nWarn++;
    else g_ep.nInfo++;
}

/* ---------- 字段名 ---------- */
static const TCHAR *iface_name(int c)
{
    switch (c) {
    case 0: return _T("未定义");
    case 1: return _T("DVI");
    case 2: return _T("HDMI-a");
    case 3: return _T("HDMI-b");
    case 4: return _T("MDDI");
    case 5: return _T("DisplayPort");
    }
    return _T("保留");
}
static const TCHAR *depth_name(int c)
{
    switch (c) {
    case 1: return _T("6 bpc");
    case 2: return _T("8 bpc");
    case 3: return _T("10 bpc");
    case 4: return _T("12 bpc");
    case 5: return _T("14 bpc");
    case 6: return _T("16 bpc");
    case 7: return _T("保留");
    }
    return _T("未定义");
}
static const TCHAR *colortype_name(int c)
{
    switch (c) {
    case 0: return _T("RGB 4:4:4");
    case 1: return _T("RGB 4:4:4 + YCrCb 4:4:4");
    case 2: return _T("RGB 4:4:4 + YCrCb 4:2:2");
    case 3: return _T("RGB 4:4:4 + YCrCb 4:4:4 + YCrCb 4:2:2");
    }
    return _T("保留");
}
/* Windows 在 DISPLAYCONFIG_TARGET_DEVICE_NAME 里返回的厂商 ID 是 EDID 第 8/9 字节的
   小端读数，这里两种字节序都接受，避免误报“读错显示器”。 */
static BOOL gpu_mfg_match(WORD gpu, WORD edidRaw)
{
    WORD sw = (WORD)((edidRaw >> 8) | (edidRaw << 8));
    return (gpu == edidRaw || gpu == sw) ? TRUE : FALSE;
}
static const TCHAR *rangelimit_flags_name(int f)
{
    if (f & 0x04) return _T("Secondary GTF");
    if (f & 0x02) return _T("仅范围限制");
    if (f & 0x01) return _T("默认 GTF");
    return _T("未声明");
}
static const TCHAR *ext_tag_short(BYTE tag)
{
    switch (tag) {
    case 0x02: return _T("CTA-861 扩展");
    case 0x10: return _T("VTB-EXT 扩展");
    case 0x20: return _T("DisplayID 2.x 扩展");
    case 0x40: return _T("DisplayID 1.x 扩展");
    case 0x50: return _T("LS-EXT 扩展");
    case 0x60: return _T("DVI-D 扩展");
    case 0x70: return _T("DisplayID 扩展");
    case 0xF0: return _T("块映射表");
    }
    return _T("未知/保留类型");
}
/* VIC 名称（用 edid_add_vic 的那张表，已提升为 g_vicTab） */
static void vic_text(int vic, TCHAR *out, int cch)
{
    DWORD w = 0, h = 0, f = 0;
    if (vic_lookup((BYTE)vic, &w, &h, &f))
        XSNPRINTF(out, cch, _T("%lu\u00d7%lu@%luHz"), (unsigned long)w, (unsigned long)h,
                  (unsigned long)f);
    else
        XSNPRINTF(out, cch, _T("未内置名称"));
}

/* ---------- 描述符字符串（0xFC/0xFF/0xFE）解码 ---------- */
static void decode_desc_string(const BYTE *d, TCHAR *out, int cch)
{
    char nm[16]; int j, n = 0;
    for (j = 5; j < 18; j++) {
        BYTE c = d[j];
        if (c == 0x0A || c == 0x00) break;
        if (c >= 0x20 && c < 0x7F) nm[n++] = (char)c;
    }
    nm[n] = 0;
    if (n > 0) XSNPRINTF(out, cch, _T("%hs"), nm);
    else out[0] = 0;
}
/* 规范要求：可打印 ASCII，或 0x0A 之后一律 0x20 填充 */
static BOOL desc_string_padding_bad(const BYTE *d)
{
    int j, nl = -1;
    for (j = 5; j < 18; j++) if (d[j] == 0x0A) { nl = j; break; }
    if (nl >= 0) {
        for (j = nl + 1; j < 18; j++) if (d[j] != 0x20 && d[j] != 0x00) return TRUE;
    } else {
        for (j = 5; j < 18; j++) if (!(d[j] >= 0x20 && d[j] <= 0x7E)) return TRUE;
    }
    return FALSE;
}

/* ---------- DTD ---------- */
static void parse_dtd_full(const BYTE *d, DtdT *t)
{
    memset(t, 0, sizeof(*t));
    t->pclkHz = (d[0] | (d[1] << 8)) * 10;
    t->ha = d[2] | ((DWORD)(d[4] & 0xF0) << 4);
    t->hb = d[3] | ((DWORD)(d[4] & 0x0F) << 8);
    t->va = d[5] | ((DWORD)(d[7] & 0xF0) << 4);
    t->vb = d[6] | ((DWORD)(d[7] & 0x0F) << 8);
    t->hmm = d[12] | ((DWORD)(d[14] & 0xF0) << 4);
    t->vmm = d[13] | ((DWORD)(d[14] & 0x0F) << 8);
    t->interlaced = (d[17] & 0x80) ? 1 : 0;
    t->htot = t->ha + t->hb;
    t->vtot = t->va + t->vb;
    if (t->htot && t->vtot && t->pclkHz) {
        double hz = (double)t->pclkHz * 1000.0 / ((double)t->htot * (double)t->vtot);
        t->hz = hz * (t->interlaced ? 2.0 : 1.0);
        t->hkhz = (double)t->pclkHz / (double)t->htot;
    }
    XSNPRINTF(t->name, 52, _T("%lux%lu%s @ %.2fHz"), (unsigned long)t->ha,
              (unsigned long)t->va, t->interlaced ? _T("i") : _T(""), t->hz);
}

/* DisplayID 1.x 20 字节详细时序 -> DtdT（布局与 displayid_detailed_20 一致，已用实机 EDID 逐条校验）
   注意：这里算出的刷新率要参与 EDID-022/023/024/061/064 与"最高时序"，不能只给模式列表用。 */
/* DisplayID “公式型”时序（Type V 0x11 / Type IX 0x24）：分辨率与刷新率都是显式字段，
   不依赖像素时钟，可直接采信（与 displayid_formula 口径一致）。 */
static void parse_did_formula(const BYTE *t, DtdT *d)
{
    DWORD ha = (DWORD)(t[1] | (t[2] << 8));
    DWORD va = (DWORD)(t[3] | (t[4] << 8));
    DWORD fq = (DWORD)t[5];
    memset(d, 0, sizeof(*d));
    if (!ha || !va || fq < 20 || fq > 2000) return;
    d->ha = ha;
    d->va = va;
    d->hz = (double)fq;
    XSNPRINTF(d->name, 52, _T("%lux%lu @ %luHz\uff08DisplayID\uff09"),
              (unsigned long)ha, (unsigned long)va, (unsigned long)fq);
}

static void parse_did_dtd20(const BYTE *t, DWORD unitHz, DtdT *d)
{
    unsigned long long pclk;
    memset(d, 0, sizeof(*d));
    pclk = (unsigned long long)(t[0] | (t[1] << 8) | (t[2] << 16)) * (unsigned long long)unitHz;
    d->pclkHz = (int)(pclk / 1000ULL);
    d->ha = (DWORD)(t[4]  | (t[5]  << 8)) + 1;
    d->hb = (DWORD)(t[6]  | (t[7]  << 8)) + 1;
    d->va = (DWORD)(t[12] | (t[13] << 8)) + 1;
    d->vb = (DWORD)(t[14] | (t[15] << 8)) + 1;
    d->htot = d->ha + d->hb;
    d->vtot = d->va + d->vb;
    if (d->htot && d->vtot && d->pclkHz) {
        d->hz = (double)d->pclkHz * 1000.0 / ((double)d->htot * (double)d->vtot);
        d->hkhz = (double)d->pclkHz / (double)d->htot;
    }
    XSNPRINTF(d->name, 52, _T("%lux%lu @ %.2fHz（DisplayID）"),
              (unsigned long)d->ha, (unsigned long)d->va, d->hz);
}

/* ---------- CTA-861 扩展块 ---------- */
static void scan_cta_block(EdidParsed *P, const BYTE *b, int idx, ExtInfo *xi)
{
    TCHAR where[24];
    int rev = b[1], off = b[2], flags = b[3];
    int native = flags & 0x0F;
    int offref, pos = 4, sawDb = 0;
    int basicAudio = (flags & 0x40) ? 1 : 0;
    int haveAudio = 0, vrrMin = 0, vrrMax = 0, frl = 0, dsc = 0;
    int svdSeen[256];

    XSNPRINTF(where, 24, _T("ext[%d]"), idx);
    P->hasCta = TRUE;
    P->ctaCount++;
    P->ctaRev = rev;
    /* CTA byte3 标志位：bit5=YCbCr444 支持，bit4=YCbCr422 支持 */
    if (flags & 0x20) g_edid444 = TRUE;
    if (flags & 0x10) g_edid422 = TRUE;
    memset(svdSeen, 0, sizeof(svdSeen));

    if (rev < 3)
        add_finding(SEV_ERR, _T("EDID-027"), where,
                    _T("CTA-861B 之前的数据块定义不完整；高刷 / HDMI 能力需要 rev 3 或 4"),
                    _T("CTA 扩展块修订版为 %d（应为 3 或 4）"), rev);

    /* 偏移非法时无法用它界定数据块区域：与参考工具一致地报 EDID-030 */
    if (off > 127)
        add_finding(SEV_ERR, _T("EDID-030"), where,
                    _T("下游必须能用该偏移切分数据块与 DTD；本工具按块尾解析并逐条检查块内数据，但与 DTD 的边界已失效"),
                    _T("CTA 的 DTD 起始偏移 %d 越界，数据块区域无法界定"), off);

    offref = (off == 0 || off > 127) ? 127 : off;
    while (pos < offref) {
        int tag = b[pos] >> 5, ln = b[pos] & 0x1F, i;
        const BYTE *p;
        if (pos + 1 + ln > 128 || (offref < 128 && pos + 1 + ln > offref)) {
            add_finding(SEV_ERR, _T("EDID-030"), where,
                        _T("数据块长度与 DTD 偏移冲突，解析到此中止；固件生成 EDID 时最常见"),
                        _T("CTA 数据块越界：字节 %d 起 tag=%d len=%d，但 DTD 偏移为 %d"),
                        pos, tag, ln, off);
            break;
        }
        p = b + pos + 1;
        sawDb = 1;
        xi->dbN++;

        if (tag == 2) {                       /* 视频数据块（SVD / VIC） */
            for (i = 0; i < ln; i++) {
                int vic = p[i] & 0x7F;
                P->svdN++;
                xi->vicN++;
                if (svdSeen[vic]) P->svdDup++;
                else svdSeen[vic] = 1;
                if (vic == 0) P->svdVic0++;
                {
                    DWORD vw = 0, vh = 0, vf = 0;
                    if (vic && !vic_lookup((BYTE)vic, &vw, &vh, &vf) &&
                        !vic_name_of(vic)) P->vicUnknown++;
                }
                if (P->vicN < 96) P->vicList[P->vicN++] = vic;
            }
        } else if (tag == 1) {                /* 音频数据块 */
            haveAudio = 1;
            P->ctaHasAudio = TRUE;
            xi->audio = TRUE;
        } else if (tag == 3 && ln >= 3) {     /* 厂商专用块 */
            long oui = (long)p[0] | ((long)p[1] << 8) | ((long)p[2] << 16);
            if (oui == 0xC45DD8L) {           /* HDMI Forum HF-VSDB */
                P->hasHdmiF = TRUE;
                if (ln >= 5) { int t = p[4] * 5; if (t > P->maxTmds) P->maxTmds = t; }
                if (ln >= 9) {
                    int vmin = p[8] & 0x3F;
                    int vmax = ((p[8] & 0xC0) << 2) | p[9];
                    if (vmin >= 20 && vmin < vmax && vmax <= 1000) { vrrMin = vmin; vrrMax = vmax; }
                }
            } else if (oui == 0x000C03L) {    /* HDMI 1.4b HDMI VSDB */
                P->hasHdmi14 = TRUE;
                if (ln >= 6) { int t = p[5] * 5; if (t > P->maxTmds) P->maxTmds = t; }
            } else if (oui == 0x00001AL) {    /* AMD FreeSync */
                P->hasFreeSync = TRUE;
                P->fsBlk = idx;
                /* 垂直区间位于厂商块 payload[5]/[6]；只采信物理上合理的值 */
                if (ln >= 13) {
                    int v1 = p[5], v2 = p[6];
                    if (v1 >= 20 && v1 < v2 && v2 <= 1000) { P->fsVMin = v1; P->fsVMax = v2; }
                }
                /* 私有区（偏移 13..14）：单字节与 16 位小端两种读法都留下，
                   高刷面板用它表达超过 255Hz 的扩展上限（见 edidcheck 的 EDID-064 口径） */
                if (ln >= 15) {
                    P->amdTailByte = p[13];
                    P->amdTailLe16 = p[13] | (p[14] << 8);
                    P->hasAmdTail = TRUE;
                }
                P->fsRawLen = (ln < 32) ? ln : 32;
                memcpy(P->fsRaw, p, P->fsRawLen);
            }
        } else if (tag == 7 && ln >= 1) {     /* 扩展标签块 */
            int ext = p[0];
            if (ext == 0x06) {                /* HDR 静态元数据 */
                P->hasHdr = TRUE;
                P->hdrPresent = 1;
                P->hdrBlk = idx;
                if (ln >= 2) P->hdrEotf = p[1];
                if (ln >= 3) P->hdrStaticMeta = p[2];
                if (ln >= 4) P->hdrMaxLumCode = p[3];
                if (ln >= 5) P->hdrMinLumCode = p[4];
                if (ln >= 6) P->hdrMaxFALLCode = p[5];
                /* CTA-861 公式：最大亮度 = 50 × 2^(码值/32) cd/m²；
                   最小亮度 = 最大亮度 × (码值/255)² / 100 */
                if (P->hdrMaxLumCode)
                    P->hdrMaxLum = 50.0 * pow(2.0, P->hdrMaxLumCode / 32.0);
                if (P->hdrMinLumCode && P->hdrMaxLum > 0)
                    P->hdrMinLum = P->hdrMaxLum * pow(P->hdrMinLumCode / 255.0, 2.0) / 100.0;
                if (P->hdrMaxFALLCode)
                    P->hdrMaxFALL = 50.0 * pow(2.0, P->hdrMaxFALLCode / 32.0);
            } else if (ext == 0x79 && ln >= 12) {   /* HF-SCDB */
                static const int frlTab[16] = { 0, 3, 6, 8, 10, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
                P->hasHdmiF = TRUE;
                if (ln > 5) { int t = p[5] * 5; if (t > P->maxTmds) P->maxTmds = t; }
                if (ln > 7) {
                    int x = (p[7] & 0xF0) >> 4;
                    if (frlTab[x] > frl) frl = frlTab[x];
                }
                if (ln > 11 && p[11]) { dsc = 1; P->hasDsc = TRUE; }
            }
        }
        pos += 1 + ln;
    }

    if (off == 0 && sawDb)
        add_finding(SEV_ERR, _T("EDID-028"), where,
                    _T("偏移 0 表示“本块既没有数据块也没有 DTD”，会掩盖后面的数据块"),
                    _T("CTA 的 DTD 起始偏移为 0，但仍解析出数据块"));
    if (off > 127)
        add_finding(SEV_ERR, _T("EDID-029"), where,
                    _T("DTD 偏移必须在 4..127 之间"),
                    _T("CTA 的 DTD 起始偏移 %d 超出块范围"), off);

    /* 块内 DTD */
    if (off > 0 && off < 128) {
        int i;
        for (i = off; i + 18 <= 127; i += 18) {
            const BYTE *d = b + i;
            if (d[0] == 0 && d[1] == 0) break;
            P->ctadtdN++;
            xi->dtdN++;
            if (P->dtdN < 96) parse_dtd_full(d, &P->dtd[P->dtdN++]);
        }
    }
    P->nativeDtdDecl = native;
    xi->nativeDecl = native;

    if (native > xi->dtdN)
        add_finding(SEV_WARN, _T("EDID-031"), where,
                    _T("标志字节 bit0..3 声明了原生 DTD 个数，必须与块内实际 DTD 数一致"),
                    _T("CTA 声明 %d 个原生 DTD，但块内只有 %d 个"), native, xi->dtdN);
    if (P->svdDup)
        add_finding(SEV_WARN, _T("EDID-032"), where,
                    _T("同一个 VIC 重复出现不会增加能力，只会浪费块空间"),
                    _T("视频数据块中存在重复 VIC（共 %d 处）"), P->svdDup);
    if (P->svdVic0)
        add_finding(SEV_WARN, _T("EDID-033"), where, _T("VIC 0 为保留值"),
                    _T("视频数据块中存在保留 VIC 0（共 %d 处）"), P->svdVic0);
    if (basicAudio && !haveAudio)
        add_finding(SEV_WARN, _T("EDID-035"), where,
                    _T("基本音频标志与音频数据块必须同时存在"),
                    _T("置了基本音频标志，但没有音频数据块"));
    if (haveAudio && !basicAudio)
        add_finding(SEV_WARN, _T("EDID-036"), where,
                    _T("基本音频标志与音频数据块必须同时存在"),
                    _T("有音频数据块，但没有置基本音频标志"));
    if (dsc && frl == 0)
        add_finding(SEV_WARN, _T("EDID-038"), where,
                    _T("HDMI 2.1 的 DSC 需要 Max_FRL_Rate 配合声明，否则主机无法确认链路能力"),
                    _T("声明了 DSC 能力，但 Max_FRL_Rate 为 0"));
    if (vrrMin && vrrMax && vrrMin >= vrrMax)
        add_finding(SEV_ERR, _T("EDID-044"), where, _T("VRR 区间必须 min < max"),
                    _T("VRR 区间非法：%d-%d Hz"), vrrMin, vrrMax);

    P->ctaBasicAudio = basicAudio ? TRUE : FALSE;
    if (vrrMax) { P->vrrMin = vrrMin; P->vrrMax = vrrMax; }
    if (frl > P->maxFrl) P->maxFrl = frl;
}

/* ---------- DisplayID 扩展块 ---------- */
static void scan_displayid_block(EdidParsed *P, const BYTE *b, int idx, ExtInfo *xi)
{
    TCHAR where[24];
    int ver = b[1], pos = 5, sect = 0, timed = 0, bad = 0, didPayload = 121;

    XSNPRINTF(where, 24, _T("ext[%d]"), idx);
    P->hasDid = TRUE;
    P->didCount++;
    P->didVer = ver;
    /* DisplayID 声明了有效载荷长度：其外是块尾填充/残留，不该当结构错误 */
    didPayload = b[2];
    if (didPayload <= 0 || didPayload > 121) didPayload = 121;
    while (pos + 3 <= 128) {
        int tag = b[pos], len = b[pos + 2];
        if (tag == 0 && len == 0) break;
        if (pos + 3 > 5 + didPayload) break;
        if (len <= 0 || pos + 3 + len > 128 || pos + 3 + len > 5 + didPayload) {
            bad = 1; break;
        }
        sect++;
        if (tag == 0x03 && len >= 20) {          /* Type I：20 字节详细时序（字段已实机校验） */
            int r, n = len / 20;
            P->didType1 += n;
            for (r = 0; r < n; r++) {
                if (P->dtdN < 96)
                    parse_did_dtd20(b + pos + 3 + r * 20, 10000UL, &P->dtd[P->dtdN++]);
            }
            timed += n;
        } else if ((tag == 0x11 || tag == 0x24) && len >= 6) {   /* Type V / Type IX：公式型 */
            int r, n = (tag == 0x11) ? (len / 7) : (len / 6);
            int unit = (tag == 0x11) ? 7 : 6;
            for (r = 0; r < n; r++) {
                DtdT d;
                if (P->dtdN >= 96) break;
                parse_did_formula(b + pos + 3 + r * unit, &d);
                if (d.hz > 0) { P->dtd[P->dtdN++] = d; timed++; }
            }
        } else if (tag == 0x04 || tag == 0x05 || tag == 0x06) {
            /* Type II / III / IV 的字段布局本工具尚未自证，不猜数值，只如实说明
               “未解析”。（Type VII 0x22 已经在上面的 20 字节分支里解析过，
               以前这里又把它算进“未解析”，报告里就会出现自相矛盾的提示。） */
            int n = len / 12;
            if (n < 1) n = 1;
            P->didUnparsed += n;
            timed += n;
        }
        pos += 3 + len;
    }
    /* 载荷之外的残余字节：偏移 ≥120 视为块尾填充（提示），否则警告。
       注意：DisplayID 末尾常有一个“0 长度子块标记”字节（如 0x1A），
       它是合法的结束标记，不能算作“多余的非零字节”，否则每台显示器都报一条噪声。 */
    if (!bad) {
        int q, nz = 0, firstNz = 0;
        int endMark = (pos < 127 && b[pos + 2] == 0) ? pos : -1;
        for (q = pos; q < 128; q++) {
            if (q == endMark) continue;              /* 合法的 0 长度结束标记 */
            if (b[q]) { nz++; if (!firstNz) firstNz = q; }
        }
        if (nz && firstNz >= 5 + didPayload)
            add_finding((firstNz >= 120) ? SEV_INFO : SEV_WARN, _T("EDID-060"), where,
                        _T("块尾非零填充不影响解析，可与固件确认是否为有意填充"),
                        _T("DisplayID 声明有效载荷 %d 字节，其外仍有 %d 个非零字节（偏移 %d 起）"),
                        didPayload, nz, firstNz);
    }

    if (P->didUnparsed)
        add_finding(SEV_INFO, _T("EDID-075"), where,
                    _T("这些类型的字段布局本工具尚未自证，故不猜数值；如该显示器最高模式缺失，请把 EDID 发回以便补解析"),
                    _T("DisplayID 含 %d 条未解析的时序子块（Type II/III/IV），时序表可能不全"),
                    P->didUnparsed);

    P->didSections += sect;
    P->didTimings += timed;
    xi->sect = sect;
    xi->timed = timed;
    if (bad)
        add_finding(SEV_ERR, _T("EDID-060"), where,
                    _T("子块长度越界会破坏整个扩展块，多数解析器会直接放弃该块"),
                    _T("DisplayID 子块长度越界（偏移 %d 处）"), pos);
}

/* ---------- 基本块 + 全部扩展块解析 ---------- */
static void edid_parse_all(const BYTE *e, DWORD len, EdidParsed *P)
{
    static const struct { DWORD w, h, freq; int byte, bit; } est[] = {
        {  720,  400,  70, 35, 7 }, {  720,  400,  88, 35, 6 },
        {  640,  480,  60, 35, 5 }, {  640,  480,  67, 35, 4 },
        {  640,  480,  72, 35, 3 }, {  640,  480,  75, 35, 2 },
        {  800,  600,  56, 35, 1 }, {  800,  600,  60, 35, 0 },
        {  800,  600,  72, 36, 7 }, {  800,  600,  75, 36, 6 },
        {  832,  624,  75, 36, 5 }, { 1024,  768,  87, 36, 4 },
        { 1024,  768,  60, 36, 3 }, { 1024,  768,  70, 36, 2 },
        { 1024,  768,  75, 36, 1 }, { 1280, 1024,  75, 36, 0 },
        { 1152,  870,  75, 37, 7 },
    };
    int i, j;

    memset(P, 0, sizeof(*P));
    if (len < 128) return;
    P->blocks = (int)(len / 128);

    P->headerOk = (e[0] == 0x00 && e[1] == 0xFF && e[2] == 0xFF && e[3] == 0xFF &&
                   e[4] == 0xFF && e[5] == 0xFF && e[6] == 0xFF && e[7] == 0x00);
    { int s = 0; for (j = 0; j < 128; j++) s += e[j]; P->csumOk = ((s & 0xFF) == 0); }
    P->mfgRaw = (WORD)((e[8] << 8) | e[9]);
    mfg_name(e, P->mfg, 8);
    P->mfgValid = (P->mfg[0] >= _T('A') && P->mfg[0] <= _T('Z') &&
                   P->mfg[1] >= _T('A') && P->mfg[1] <= _T('Z') &&
                   P->mfg[2] >= _T('A') && P->mfg[2] <= _T('Z'));
    P->prod = (WORD)(e[10] | (e[11] << 8));
    P->serial = (DWORD)e[12] | ((DWORD)e[13] << 8) | ((DWORD)e[14] << 16) | ((DWORD)e[15] << 24);
    P->week = e[16]; P->year = e[17] + 1990;
    P->version = e[18]; P->revision = e[19];
    P->digital = (e[20] & 0x80) ? TRUE : FALSE;
    P->ifCode = e[20] & 0x0F;
    P->depthCode = (e[20] >> 4) & 0x07;
    P->colorType = (e[24] >> 3) & 0x03;
    P->sizeH = e[21]; P->sizeV = e[22];
    if (P->sizeH && P->sizeV)
        P->diagInch = sqrt((double)P->sizeH * P->sizeH + (double)P->sizeV * P->sizeV) / 2.54;
    else if (!P->sizeH && P->sizeV) { P->aspectMode = 1; P->aspect = (P->sizeV + 99) / 100.0; }
    else if (P->sizeH && !P->sizeV) { P->aspectMode = 2; P->aspect = (P->sizeH + 99) / 100.0; }
    P->gamma100 = e[23];
    P->features = e[24];
    P->standby = (e[24] & 0x80) ? TRUE : FALSE;
    P->suspend = (e[24] & 0x40) ? TRUE : FALSE;
    P->activeOff = (e[24] & 0x20) ? TRUE : FALSE;
    P->srgb = (e[24] & 0x04) ? TRUE : FALSE;
    P->prefTiming = (e[24] & 0x02) ? TRUE : FALSE;
    P->contFreq = (e[24] & 0x01) ? TRUE : FALSE;
    P->extCount = e[126];

    /* 色度坐标（10 位精度）与色域三角、容积 / 覆盖率 */
    {
        double R[2], G[2], B[2];
        P->rx = (double)((e[27] << 2) | ((e[25] >> 6) & 3)) / 1024.0;
        P->ry = (double)((e[28] << 2) | ((e[25] >> 4) & 3)) / 1024.0;
        P->gx = (double)((e[29] << 2) | ((e[25] >> 2) & 3)) / 1024.0;
        P->gy = (double)((e[30] << 2) | (e[25] & 3)) / 1024.0;
        P->bx = (double)((e[31] << 2) | ((e[26] >> 6) & 3)) / 1024.0;
        P->by = (double)((e[32] << 2) | ((e[26] >> 4) & 3)) / 1024.0;
        P->wx = (double)((e[33] << 2) | ((e[26] >> 2) & 3)) / 1024.0;
        P->wy = (double)((e[34] << 2) | (e[26] & 3)) / 1024.0;
        R[0] = P->rx; R[1] = P->ry;
        G[0] = P->gx; G[1] = P->gy;
        B[0] = P->bx; B[1] = P->by;
        gamut_eval(R, G, B, P);
    }

    for (j = 0; j < (int)(sizeof(est) / sizeof(est[0])); j++)
        if (e[est[j].byte] & (1 << est[j].bit)) P->estN++;
    if (e[35] & 0x80 || e[36] & 0x80) P->estMfg = 1;

    for (i = 38; i < 54; i += 2) {
        int x = e[i], y = e[i + 1];
        if (x == 0x01 && y == 0x01) continue;
        if (x == 0x00) { P->stdInvalid++; continue; }
        P->stdN++;
    }

    /* 基本块 4 个描述符 */
    for (i = 0; i < 4; i++) {
        const BYTE *d = e + 54 + i * 18;
        if (d[0] || d[1]) {
            P->descDtd++;
            if (i == 0) P->firstDescDtd = 1;
            if (P->dtdN < 96) parse_dtd_full(d, &P->dtd[P->dtdN++]);
        } else if (d[2]) {
            P->descInvalid++;
            add_finding(SEV_ERR, _T("EDID-011"), _T("base[54:126]"),
                        _T("前两字节为 0 表示“显示器描述符”，此时第 3 字节必须为 0"),
                        _T("第 %d 个描述符非法（前两字节为 0，但第 3 字节为 0x%02X）"), i + 1, d[2]);
        } else {
            switch (d[3]) {
            case 0xFC: P->descName++; decode_desc_string(d, P->name, 80); break;
            case 0xFF: P->descSerial++; decode_desc_string(d, P->serialStr, 80); break;
            case 0xFE: P->descAscii++; break;
            case 0xFD:
                P->descRange++; P->rangeOk = TRUE;
                P->vmin = d[5]; P->vmax = d[6];
                P->hmin = d[7]; P->hmax = d[8];
                P->maxpclk = d[9] * 10; P->rangeFlags = d[10];
                break;
            case 0x10: P->descDummy++; break;
            default:   P->descOther++; break;
            }
            if (d[3] == 0xFC || d[3] == 0xFF || d[3] == 0xFE) {
                if (desc_string_padding_bad(d))
                    add_finding(SEV_WARN, _T("EDID-012"), _T("base[54:126]"),
                                _T("字符串应为可打印 ASCII，或 0x0A 之后一律用 0x20 填充"),
                                _T("第 %d 个字符串描述符（tag 0x%02X）填充不规范"), i + 1, d[3]);
            }
        }
    }

    /* 像素密度（优先用首个 DTD 的物理尺寸，其次用基本块声明尺寸） */
    if (P->dtdN > 0 && P->dtd[0].ha) {
        double wmm = P->dtd[0].hmm ? (double)P->dtd[0].hmm : (double)P->sizeH * 10.0;
        if (wmm > 0.0) P->ppi = (int)((double)P->dtd[0].ha / (wmm / 25.4) + 0.5);
    } else if (P->sizeH) {
        P->ppi = 0;
    }

    /* 扩展块 */
    for (i = 1; i < P->blocks; i++) {
        const BYTE *b = e + 128 * i;
        ExtInfo *xi = NULL;
        int s = 0;
        for (j = 0; j < 128; j++) s += b[j];
        P->extTag[b[0]]++;
        if (P->extN < 16) {
            xi = &P->ext[P->extN++];
            memset(xi, 0, sizeof(*xi));
            xi->idx = i;
            xi->tag = b[0];
        }
        if ((s & 0xFF) != 0) {
            P->extBadCsum++;
            add_finding(SEV_ERR, _T("EDID-004"), _T("ext[127]"),
                        _T("把该块累加和改成 0 即可：校验字节应写入 0x%02X"),
                        _T("扩展块 #%d（%s）校验和错误，累加和为 0x%02X"),
                        i, ext_tag_short(b[0]), s & 0xFF);
        }
        if (b[0] == 0x02) { if (xi) scan_cta_block(P, b, i, xi); }
        else if (b[0] == 0x70 || b[0] == 0x20 || b[0] == 0x40) {
            if (xi) scan_displayid_block(P, b, i, xi);
            /* tag=0x70 是 DisplayID 2.0 的扩展块标签；版本字节却是 1.x 属自相矛盾 */
            if (b[0] == 0x70 && (b[1] >> 4) < 2) {
                TCHAR w2[24];
                XSNPRINTF(w2, 24, _T("ext[%d][1]"), i);
                add_finding(SEV_WARN, _T("EDID-063"), w2,
                            _T("DisplayID 2.0 用扩展标签 0x70 + 版本 2.x；1.x 应用其它标签，少数解析器会按 2.0 解析失败"),
                            _T("DisplayID 扩展块 tag=0x70（2.0）但版本字节=0x%02X（%d.%d）自相矛盾"),
                            b[1], b[1] >> 4, b[1] & 0x0F);
            }
        }
        else if (b[0] == 0x10) { /* VTB-EXT：只含 DTD */ }
        else if (b[0] == 0xF0) { /* 块映射表 */ }
        else {
            P->unknownExt++;
            add_finding(SEV_WARN, _T("EDID-073"), _T("ext[0]"),
                        _T("未知扩展块会被主机忽略，本工具也只能跳过其内部时序"),
                        _T("块 #%d 的扩展标签 0x%02X 不是已知类型"), i, b[0]);
        }
    }
}

/* ==================================================================== */
/*  NVIDIA NVAPI：DP 链路实测（当前链路速率 / lane 数 / bpc）              */
/*  说明：Windows 通用 API 拿不到 DP 链路速率与 DSC 状态；NVAPI 提供       */
/*        NvAPI_GetDisplayPortInfo（结构 NV_DISPLAY_PORT_INFO_V1）。       */
/*  结构与枚举摘自 NVIDIA 官方仓库 NVIDIA/nvapi 的 nvapi.h（MIT 许可）；   */
/*  接口 ID 摘自同仓库 nvapi_interface.h 的 nvapi_interface_table。        */
/*  函数是 cdecl，运行时经 nvapi_QueryInterface(ID) 取地址。               */
/* ==================================================================== */
#define NV_ID_INITIALIZE      0x0150e828u
#define NV_ID_GET_DISP_HANDLE 0x35c29134u
#define NV_ID_GET_OUTPUT_ID   0xd995937eu
#define NV_ID_GET_DP_INFO     0xc64ff367u

typedef struct {                     /* 对应 NV_DISPLAY_PORT_INFO_V1（44 字节） */
    unsigned version, dpcd_ver, maxLinkRate, maxLaneCount, curLinkRate, curLaneCount;
    unsigned colorFormat, dynamicRange, colorimetry, bpc;
    unsigned flags;                  /* 28 位布尔 + 4 位保留 = 1 个字 */
} NvDpInfo;
typedef char nv_dpinfo_size_ok[(sizeof(NvDpInfo) == 44) ? 1 : -1];

typedef int (__cdecl *NvQfT)(unsigned id);
typedef void *(__cdecl *NvQfPtrT)(unsigned id);
typedef int (__cdecl *NvInitT)(void);
typedef int (__cdecl *NvGetHandleT)(const char *name, void **h);
typedef int (__cdecl *NvGetOutT)(void *h, unsigned *outId);
typedef int (__cdecl *NvGetDpInfoT)(void *h, unsigned outId, NvDpInfo *info);

typedef struct {
    BOOL  ok;
    unsigned dpcdVer, maxRate, maxLanes, curRate, curLanes, bpc, colorFormat;
    double curGbps, maxGbps;
} NvLinkInfo;

static void nv_rate_name(unsigned code, TCHAR *out, int cch)
{
    switch (code) {
    case 0x06: XSNPRINTF(out, cch, _T("RBR 1.62Gbps")); break;
    case 0x0A: XSNPRINTF(out, cch, _T("HBR 2.7Gbps")); break;
    case 0x14: XSNPRINTF(out, cch, _T("HBR2 5.4Gbps")); break;
    case 0x1E: XSNPRINTF(out, cch, _T("HBR3 8.1Gbps")); break;
    case 0x08: XSNPRINTF(out, cch, _T("eDP 2.16Gbps")); break;
    case 0x09: XSNPRINTF(out, cch, _T("eDP 2.43Gbps")); break;
    case 0x0C: XSNPRINTF(out, cch, _T("eDP 3.24Gbps")); break;
    case 0x10: XSNPRINTF(out, cch, _T("eDP 4.32Gbps")); break;
    default:   XSNPRINTF(out, cch, _T("速率码 0x%02X"), code); break;
    }
}

static double nv_rate_gbps(unsigned code)
{
    switch (code) {
    case 0x06: return 1.62;
    case 0x0A: return 2.70;
    case 0x14: return 5.40;
    case 0x1E: return 8.10;
    case 0x08: return 2.16;
    case 0x09: return 2.43;
    case 0x0C: return 3.24;
    case 0x10: return 4.32;
    default: return 0.0;
    }
}

/* NVAPI 共用入口：只初始化一次，之后按接口 ID 取函数地址 */
static void *g_nvQf = NULL;
static int   g_nvState = 0;              /* 0 未试 1 可用 -1 不可用 */

static void *nv_query(unsigned id)
{
    if (g_nvState == 0) {
        HMODULE h;
        g_nvState = -1;
        h = LoadLibraryW(L"nvapi.dll");
        if (!h) h = LoadLibraryW(L"nvapi64.dll");
        if (h) {
            NvQfT qf = (NvQfT)(void *)GetProcAddress(h, "nvapi_QueryInterface");
            if (qf) {
                NvInitT init = (NvInitT)(void *)qf(NV_ID_INITIALIZE);
                if (init && init() == 0) { g_nvQf = (void *)qf; g_nvState = 1; }
            }
        }
    }
    if (g_nvState != 1 || !g_nvQf) return NULL;
    return ((NvQfPtrT)g_nvQf)(id);
}

/* NVIDIA GPU 侧 HDCP 能力（熔丝 / 密钥来源 / 密钥状态）：
   能把“GPU 根本没有 HDCP 密钥”与“只是链路状态读不到”区分开。 */
#define NV_ID_GET_GPUS_FROM_DISP 0x34ef9506u
#define NV_ID_GET_HDCP_STATUS    0xf089eef5u

typedef struct { unsigned version, fuseState, keySource, keySourceState; } NvHdcpStatus;
typedef char nv_hdcp_size_ok[(sizeof(NvHdcpStatus) == 16) ? 1 : -1];
typedef int (__cdecl *NvGetGpusT)(void *hDisplay, void **handles, unsigned *count);
typedef int (__cdecl *NvGetHdcpT)(void *hGpu, NvHdcpStatus *st);

static void nv_hdcp_text(int fuse, int keySrc, int keyState, TCHAR *out, int cch)
{
    const TCHAR *fs = _T("未知"), *ks = _T("未知"), *kst = _T("未知");
    switch (fuse) {
    case 1: fs = _T("已禁用"); break;
    case 2: fs = _T("已启用"); break;
    default: break;
    }
    switch (keySrc) {
    case 1: ks = _T("无"); break;
    case 2: ks = _T("CryptoROM"); break;
    case 3: ks = _T("SBIOS"); break;
    case 4: ks = _T("I2C ROM"); break;
    case 5: ks = _T("熔丝"); break;
    default: break;
    }
    switch (keyState) {
    case 1: kst = _T("缺失"); break;
    case 2: kst = _T("存在"); break;
    default: break;
    }
    XSNPRINTF(out, cch, _T("熔丝=%s ｜ 密钥来源=%s ｜ 密钥状态=%s"), fs, ks, kst);
}

static BOOL nvapi_gpu_hdcp(const TCHAR *gdiName, EdidParsed *P)
{
    NvGetHandleT pGetHandle;
    NvGetGpusT pGetGpus;
    NvGetHdcpT pGetHdcp;
    void *hDisplay = NULL, *gpus[8];
    unsigned nGpu = 0;
    NvHdcpStatus st;
    int r;
    char nameA[64];

    P->nvHdcpOk = FALSE;
    if (!gdiName || !gdiName[0]) return FALSE;
    pGetHandle = (NvGetHandleT)nv_query(NV_ID_GET_DISP_HANDLE);
    pGetGpus = (NvGetGpusT)nv_query(NV_ID_GET_GPUS_FROM_DISP);
    pGetHdcp = (NvGetHdcpT)nv_query(NV_ID_GET_HDCP_STATUS);
    if (!pGetHandle || !pGetGpus || !pGetHdcp) return FALSE;
    if (WideCharToMultiByte(CP_ACP, 0, gdiName, -1, nameA, sizeof(nameA), NULL, NULL) == 0)
        return FALSE;
    if (pGetHandle(nameA, &hDisplay) != 0 || !hDisplay) return FALSE;
    memset(gpus, 0, sizeof(gpus));
    if (pGetGpus(hDisplay, gpus, &nGpu) != 0 || nGpu == 0 || !gpus[0]) return FALSE;
    memset(&st, 0, sizeof(st));
    st.version = (unsigned)(sizeof(NvHdcpStatus) | (1u << 16));
    r = pGetHdcp(gpus[0], &st);
    if (r != 0) return FALSE;
    P->nvHdcpOk = TRUE;
    P->nvHdcpFuse = (int)st.fuseState;
    P->nvHdcpKeySrc = (int)st.keySource;
    P->nvHdcpKeyState = (int)st.keySourceState;
    return TRUE;
}

/* 读取指定 GDI 显示器的 DP 链路实测值；成功返回 TRUE */
static BOOL nvapi_dp_link(const TCHAR *gdiName, NvLinkInfo *out)
{
    NvGetHandleT pGetHandle;
    NvGetOutT pGetOut;
    NvGetDpInfoT pGetDp;
    char nameA[64];
    void *h = NULL;
    unsigned outId = 0;
    NvDpInfo info;
    int st;

    memset(out, 0, sizeof(*out));
    if (!gdiName || !gdiName[0]) return FALSE;
    pGetHandle = (NvGetHandleT)nv_query(NV_ID_GET_DISP_HANDLE);
    pGetOut = (NvGetOutT)nv_query(NV_ID_GET_OUTPUT_ID);
    pGetDp = (NvGetDpInfoT)nv_query(NV_ID_GET_DP_INFO);
    if (!pGetHandle || !pGetOut || !pGetDp) return FALSE;

    if (WideCharToMultiByte(CP_ACP, 0, gdiName, -1, nameA, sizeof(nameA), NULL, NULL) == 0)
        return FALSE;
    if (pGetHandle(nameA, &h) != 0 || !h) return FALSE;
    if (pGetOut(h, &outId) != 0) return FALSE;
    memset(&info, 0, sizeof(info));
    info.version = (unsigned)(sizeof(NvDpInfo) | (1u << 16));
    st = pGetDp(h, outId, &info);
    if (st != 0) return FALSE;

    if (!(info.flags & 1u)) return FALSE;      /* 该目标不是 DP 链路（如 HDMI 连接），不参与 */
    out->ok = TRUE;
    out->dpcdVer = info.dpcd_ver;
    out->maxRate = info.maxLinkRate;
    out->maxLanes = info.maxLaneCount;
    out->curRate = info.curLinkRate;
    out->curLanes = info.curLaneCount;
    out->bpc = info.bpc;
    out->colorFormat = info.colorFormat;
    out->curGbps = nv_rate_gbps(info.curLinkRate) * (double)(info.curLaneCount ? info.curLaneCount : 0) * 0.8;
    out->maxGbps = nv_rate_gbps(info.maxLinkRate) * (double)(info.maxLaneCount ? info.maxLaneCount : 0) * 0.8;
    return TRUE;
}

static const TCHAR *nv_bpc_name(unsigned bpc)
{
    switch (bpc) {
    case 1: return _T("6bpc");
    case 2: return _T("8bpc");
    case 3: return _T("10bpc");
    case 4: return _T("12bpc");
    case 5: return _T("16bpc");
    default: return _T("未知");
    }
}

/* NV_DP_COLOR_FORMAT 的官方定义（nvapi.h）：
     NV_DP_COLOR_FORMAT_RGB = 0,
     NV_DP_COLOR_FORMAT_YCbCr422,     // = 1
     NV_DP_COLOR_FORMAT_YCbCr444,     // = 2
   以前这里把 1/2 写反了（当成 1=444、2=422），于是 YCbCr444 会被显示成 YCbCr422。 */
static const TCHAR *nv_color_name(unsigned cf)
{
    switch (cf) {
    case 0: return _T("RGB");
    case 1: return _T("YCbCr422");
    case 2: return _T("YCbCr444");
    default: return _T("其它");
    }
}

/* ==================================================================== */
/*  公司规则文件（rules.json）                                            */
/*  与参考工具 edidcheck.py 的规则编号对齐：                              */
/*    034 未内置名称的 VIC（提示）                                        */
/*    039 HDR 静态元数据  040 DSC  041 VRR                               */
/*    043 VRR 上限下限   046 厂商代码  047 型号名正则                     */
/*    048/049 面板尺寸   050 最高刷新率上限  070 最高刷新率下限           */
/*    071 要求用 DisplayID Type I 声明时序                                */
/*  载入方式：命令行 --rules <文件>，或程序目录下放 rules.json 自动载入。   */
/* ==================================================================== */
typedef struct {
    BOOL  loaded;
    TCHAR path[MAX_PATH];
    char  expectMfg[16];
    char  nameRegex[128];
    TCHAR expectMfgW[16];
    TCHAR nameRegexW[128];
    double minSizeInch, maxSizeInch;
    int   maxRefreshHz, minVrrMaxHz, minTopRefreshHz;
    int   requireHdr, requireDsc, requireVrr, requireDidTimings;
    double minSrgbCov, minP3Cov;        /* 色域覆盖率下限（%） */
    int   minHdrLum;                    /* HDR 最大亮度下限（nits） */
    int   maxVrrMin;                    /* VRR 下限允许的最大值（Hz） */
    int   maxPclkHz;                    /* 最大像素时钟上限（MHz） */
    char  reqVics[96];                  /* 必备 VIC 列表，如 "16,97,63" */
} RuleSet;
static RuleSet g_rules;
static HANDLE  g_hMutex = NULL;       /* 单实例互斥句柄（进程结束自动释放） */
static double  g_nvMeasured = 0.0;   /* NVAPI 实测的当前链路有效带宽（Gbps） */
static NvLinkInfo g_nvLink;           /* NVAPI 实测明细（规则与报告共用，只测一次） */
static TCHAR      g_measuredBy[24] = _T("");   /* 实测来源：NVIDIA NVAPI / AMD ADLX */
static BOOL       g_nvLinkTried = FALSE;
static TCHAR      g_nvAdvice[240] = _T("");

typedef int (__cdecl *AdlxInitF)(unsigned __int64 version, void **ppSystem);
typedef int (__cdecl *AdlxVerF)(const char **version);
typedef int (__cdecl *AdlxTermF)(void);

/* ADLX 各方法的 __stdcall 原型（取自官方头文件的虚表条目） */
typedef int (__stdcall *AdlxGetSvcsF)(void *pThis, void **pp);
typedef int (__stdcall *AdlxGetDisplaysF)(void *pThis, void **pp);
typedef int (__stdcall *AdlxAtF)(void *pThis, unsigned idx, void **ppItem);
typedef int (__stdcall *AdlxGetHdcpF)(void *pThis, void *pDisplay, void **pp);
typedef int (__stdcall *AdlxGetConnF)(void *pThis, void *pDisplay, void **pp);
typedef int (__stdcall *AdlxGetLinkRateF)(void *pThis, int *rate);
typedef int (__stdcall *AdlxGetLanesF)(void *pThis, unsigned *lanes);
typedef int (__stdcall *AdlxIsF)(void *pThis, int *b);
typedef int (__stdcall *AdlxQIF)(void *pThis, const wchar_t *iid, void **pp);
typedef int (__stdcall *AdlxSizeF)(void *pThis, unsigned *n);

typedef struct {
    BOOL  ok;                     /* 是否读到链路 */
    int   linkRate;               /* ADLX_DP_LINK_RATE */
    unsigned lanes;
    double gbps;
    BOOL  hdcpOk, hdcpSupported, hdcpEnabled;
    TCHAR dll[32];                /* 实际加载到的 ADLX 库名 */
    TCHAR trace[280];             /* 各步骤返回码（失败时打进报告，便于远程定位） */
    TCHAR ver[24];                /* ADLX 版本 */
    TCHAR note[220];              /* 失败时给出的步骤说明 */
} AmdLink;

static const TCHAR *adlx_rate_name(int r, double *gbps)
{
    switch (r) {
    case 1: *gbps = 1.62; return _T("RBR 1.62Gbps");
    case 2: *gbps = 2.16; return _T("2.16Gbps");
    case 3: *gbps = 2.43; return _T("2.43Gbps");
    case 4: *gbps = 2.70; return _T("HBR 2.7Gbps");
    case 5: *gbps = 5.40; return _T("HBR2 5.4Gbps");
    case 6: *gbps = 8.10; return _T("HBR3 8.1Gbps");
    case 7: *gbps = 10.0; return _T("UHBR10 10Gbps");
    case 8: *gbps = 13.5; return _T("UHBR13.5 13.5Gbps");
    case 9: *gbps = 20.0; return _T("UHBR20 20Gbps");
    default: *gbps = 0.0; return _T("未知速率");
    }
}

/* 读 AMD 侧链路与 HDCP（失败时把哪一步失败写进 note，便于远程定位） */
static BOOL amd_adlx_read(AmdLink *out)
{
    static int state = 0;                 /* 0 未试 1 可用 -1 不可用 */
    static const WCHAR *dllName = NULL;
    static AdlxInitF pInit = NULL;
    static AdlxTermF pTerm = NULL;
    static AdlxVerF pVer = NULL;
    HMODULE h;
    void *sys = NULL, *svc = NULL, *list = NULL, *disp = NULL, *conn = NULL, *hdcp = NULL;
    int rc, i;
    double gb = 0.0;

    memset(out, 0, sizeof(*out));
    if (state == 0) {
        const WCHAR *names[4];
        state = -1;
        names[0] = L"amdadlx32.dll"; names[1] = L"amdadlx64.dll";
        names[2] = L"ADLX.dll";      names[3] = L"amdadlx.dll";
        for (i = 0; i < 4; i++) {
            h = LoadLibraryW(names[i]);
            if (!h) continue;
            pVer = (AdlxVerF)(void *)GetProcAddress(h, "ADLXQueryVersion");
            pInit = (AdlxInitF)(void *)GetProcAddress(h, "ADLXInitialize");
            pTerm = (AdlxTermF)(void *)GetProcAddress(h, "ADLXTerminate");
            if (pInit) { dllName = names[i]; state = 1; }
            break;
        }
    }
    if (state != 1 || !pInit) {
        _tcscpy(out->note, _T("未找到可用的 ADLX 运行库（试过 amdadlx32/amdadlx64/ADLX.dll）"));
        return FALSE;
    }
    rc = pInit(0, &sys);
    if (rc != 0 || !sys) {
        XSNPRINTF(out->note, 220, _T("ADLXInitialize 失败 0x%08X"), (unsigned)rc);
        return FALSE;
    }
    /* 记录库名与版本，写进报告便于远程定位 */
    if (dllName) {
        int k;
        for (k = 0; dllName[k] && k < 31; k++) out->dll[k] = dllName[k];
        out->dll[k] = 0;
    }
    if (pVer) {
        const char *v = NULL;
        if (pVer(&v) == 0 && v) {
            int k;
            for (k = 0; v[k] && k < 23; k++) out->ver[k] = (TCHAR)v[k];
            out->ver[k] = 0;
        }
    }
    /* ---- 逐步执行并把返回码记进 trace（ADLX 的 IID 就是接口名字符串） ---- */
    {
        unsigned nDisp = 0;
        int rcV2 = -1, rcList = -1, rcAt = -1, rcSize = -1, rcConn = -1, rcSup = -1, rcRate = -1, rcLanes = -1;
        int rcHdcp = -1, rcHsup = -1, rcHen = -1;
        int rate = 0;
        unsigned lanes = 0;
        void *svc2 = NULL;
        TCHAR tr[280];
        int tn = 0;

        /* IADLXSystem::GetDisplaysServices (vtbl 3) */
        rc = ((AdlxGetSvcsF)(((void **)(*(void ***)sys))[3]))(sys, &svc);
        tn += _sntprintf(tr + tn, (int)(sizeof(tr) / sizeof(TCHAR)) - tn, _T("svc=%d "), rc);
        if (rc != 0 || !svc) goto trace_out;
        /* 扩展接口：QueryInterface(L"IADLXDisplayServices2")（QueryInterface 在所有接口里都是下标 2） */
        rcV2 = ((AdlxQIF)(((void **)(*(void ***)svc))[2]))(svc, L"IADLXDisplayServices2", &svc2);
        if (rcV2 != 0 || !svc2) svc2 = NULL;
        /* IADLXDisplayServices::GetDisplays (vtbl 4) */
        rcList = ((AdlxGetDisplaysF)(((void **)(*(void ***)svc))[4]))(svc, &list);
        if (rcList != 0 || !list) goto trace_out;
        /* IADLXDisplayList::Size (3) / At (7) */
        rcSize = ((AdlxSizeF)(((void **)(*(void ***)list))[3]))(list, &nDisp);
        rcAt = ((AdlxAtF)(((void **)(*(void ***)list))[7]))(list, 0, &disp);
        if (rcAt != 0 || !disp) goto trace_out;
        /* 连接性接口：先走 DisplayServices2，失败再试显示器自身 QueryInterface */
        if (svc2) rcConn = ((AdlxGetConnF)(((void **)(*(void ***)svc2))[21]))(svc2, disp, &conn);
        if (!conn) rcConn = ((AdlxQIF)(((void **)(*(void ***)disp))[2]))(disp, L"IADLXDisplayConnectivityExperience", &conn);
        if (conn) {
            int sup = 0;
            rcSup = ((AdlxIsF)(((void **)(*(void ***)conn))[3]))(conn, &sup);   /* IsSupportedDPLink */
            if (rcSup == 0 && !sup) { out->note[0] = 0; _tcscpy(out->note, _T("ADLX 报告该接口不支持 DP 链路信息")); }
            rcRate = ((AdlxGetLinkRateF)(((void **)(*(void ***)conn))[7]))(conn, &rate);
            rcLanes = ((AdlxGetLanesF)(((void **)(*(void ***)conn))[8]))(conn, &lanes);
            if (rcRate == 0 && rcLanes == 0) {
                (void)adlx_rate_name(rate, &gb);
                out->ok = TRUE;
                out->linkRate = rate;
                out->lanes = lanes;
                out->gbps = gb * (double)lanes * 0.8;
            }
        }
        /* HDCP：DisplayServices::GetHDCP (17) 失败则显示器自身 QueryInterface */
        rcHdcp = ((AdlxGetHdcpF)(((void **)(*(void ***)svc))[17]))(svc, disp, &hdcp);
        if ((rcHdcp != 0 || !hdcp))
            rcHdcp = ((AdlxQIF)(((void **)(*(void ***)disp))[2]))(disp, L"IADLXDisplayHDCP", &hdcp);
        if (hdcp) {
            int sup = 0, en = 0;
            rcHsup = ((AdlxIsF)(((void **)(*(void ***)hdcp))[3]))(hdcp, &sup);
            rcHen = ((AdlxIsF)(((void **)(*(void ***)hdcp))[4]))(hdcp, &en);
            if (rcHsup == 0 && rcHen == 0) {
                out->hdcpOk = TRUE;
                out->hdcpSupported = sup ? TRUE : FALSE;
                out->hdcpEnabled = en ? TRUE : FALSE;
            }
        }
trace_out:
        XSNPRINTF(tr + tn, (int)(sizeof(tr) / sizeof(TCHAR)) - tn,
                  _T("v2=%d list=%d size=%d at=%d 台数=%u conn=%d 支持DP=%d rate=%d lanes=%d hdcp=%d sup=%d en=%d"),
                  rcV2, rcList, rcSize, rcAt, nDisp, rcConn, rcSup, rcRate, rcLanes, rcHdcp, rcHsup, rcHen);
        _tcscpy(out->trace, tr);
        if (!out->ok && !out->hdcpOk && !out->note[0])
            _tcscpy(out->note, _T("ADLX 已初始化但链路/HDCP 未取到，详见步骤码"));
        goto done;
    }
done:
    if (pTerm) pTerm();
    return out->ok || out->hdcpOk;
}

/* 只实测一次；无 NVIDIA 显卡 / 无 NVAPI / 非 DP 链路 / 分析 EDID 文件时返回 FALSE */
static AmdLink    g_amdLink;                   /* AMD ADLX 实测明细 */

/* 让链路实测数据失效，下次 link_measured() 会重新测。
   DP 链路速率跟着模式走（540Hz 要 HBR3+DSC，60Hz 可能只有 HBR2），
   以前全局只测一次，切完模式报告里还是启动时那套数据，结论就错了。 */
static void link_invalidate(void)
{
    g_nvLinkTried = FALSE;
    g_nvMeasured = 0.0;
    g_measuredBy[0] = 0;
    g_nvAdvice[0] = 0;
    memset(&g_nvLink, 0, sizeof(g_nvLink));
    memset(&g_amdLink, 0, sizeof(g_amdLink));
}

static BOOL link_measured(void)
{
    if (!g_nvLinkTried) {
        g_nvLinkTried = TRUE;
        memset(&g_nvLink, 0, sizeof(g_nvLink));
        if (!g_edidFile[0] && nvapi_dp_link(sel_dev_t(), &g_nvLink) && g_nvLink.ok) {
            TCHAR rn[32];
            g_nvMeasured = g_nvLink.curGbps;
            _tcscpy(g_measuredBy, _T("NVIDIA NVAPI"));
            nv_rate_name(g_nvLink.curRate, rn, 32);
            XSNPRINTF(g_nvAdvice, 240,
                      _T("DPCD 实测链路 %s × %lu lane = %.2f Gbps（NVIDIA NVAPI）；"
                         "需求超过该值就必须启用 DSC"),
                      rn, (unsigned long)g_nvLink.curLanes, g_nvLink.curGbps);
        } else if (g_adlxOptIn && !g_edidFile[0] && amd_adlx_read(&g_amdLink) && g_amdLink.ok) {
            double gb = 0.0;
            const TCHAR *rn = adlx_rate_name(g_amdLink.linkRate, &gb);
            g_nvMeasured = g_amdLink.gbps;
            _tcscpy(g_measuredBy, _T("AMD ADLX"));
            XSNPRINTF(g_nvAdvice, 240,
                      _T("DPCD 实测链路 %s × %lu lane = %.2f Gbps（AMD ADLX）；"
                         "需求超过该值就必须启用 DSC"),
                      rn, (unsigned long)g_amdLink.lanes, g_amdLink.gbps);
        }
    }
    return g_nvMeasured > 0.0;
}
/* 极简 JSON：扁平对象，值支持 "字符串" / 数字 / true / false（够规则文件用）；
   同时容忍 // 注释、行尾逗号与 UTF-8 BOM，便于手工编辑。 */
static const char *json_find(const char *s, const char *key)
{
    char pat[80];
    const char *p;
    size_t n;
    _snprintf(pat, sizeof(pat), "\"%s\"", key);
    n = strlen(pat);
    for (p = s; (p = strstr(p, pat)) != NULL; p += n) {
        const char *q = p + n;
        while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
        if (*q == ':') {
            q++;
            while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
            return q;
        }
    }
    return NULL;
}

static BOOL json_num(const char *s, const char *key, double *out)
{
    const char *v = json_find(s, key);
    char *end = NULL;
    double d;
    if (!v) return FALSE;
    d = strtod(v, &end);
    if (end == v) return FALSE;
    *out = d;
    return TRUE;
}

static BOOL json_bool(const char *s, const char *key, int *out)
{
    const char *v = json_find(s, key);
    if (!v) return FALSE;
    if (!_strnicmp(v, "true", 4)) { *out = 1; return TRUE; }
    if (!_strnicmp(v, "false", 5)) { *out = 0; return TRUE; }
    return FALSE;
}

static BOOL json_str(const char *s, const char *key, char *out, size_t cap)
{
    const char *v = json_find(s, key);
    size_t n = 0;
    if (!v || *v != '"') return FALSE;
    v++;
    while (*v && *v != '"' && n + 1 < cap) {
        if (*v == '\\' && v[1]) v++;
        out[n++] = *v++;
    }
    out[n] = 0;
    return TRUE;
}

/* 型号名正则：只支持 ^ $ .* 与字面量（不区分大小写），够产线核对用 */
/* 型号名正则：只支持 ^ $ .* 与字面量（不区分大小写），够产线核对用（宽字符版） */
static BOOL simple_regex(const TCHAR *pat, const TCHAR *txt)
{
    TCHAR p[160], t[160];
    size_t i, n;
    int anchorS = 0, anchorE = 0;
    if (!pat || !pat[0] || !txt) return FALSE;
    _tcsncpy(p, pat, 159); p[159] = 0;
    _tcsncpy(t, txt, 159); t[159] = 0;
    for (i = 0; p[i]; i++) p[i] = (TCHAR)tolower((unsigned char)p[i]);
    for (i = 0; t[i]; i++) t[i] = (TCHAR)tolower((unsigned char)t[i]);
    n = _tcslen(p);
    if (n && p[0] == _T('^')) { anchorS = 1; memmove(p, p + 1, (n) * sizeof(TCHAR)); n--; }
    if (n && p[n - 1] == _T('$')) { anchorE = 1; p[n - 1] = 0; n--; }
    if (anchorS && anchorE) return _tcsstr(t, p) == t && _tcslen(t) == n;
    if (anchorS) return _tcsncmp(t, p, n) == 0;
    if (anchorE) {
        size_t lt = _tcslen(t);
        return lt >= n && _tcscmp(t + lt - n, p) == 0;
    }
    return _tcsstr(t, p) != NULL;
}

static void rules_load(const TCHAR *path)
{
    HANDLE hf;
    DWORD size = 0, rd = 0;
    char *buf;
    const char *p;
    char tmp[160];
    double d;

    memset(&g_rules, 0, sizeof(g_rules));
    hf = CreateFile(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
                    FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) return;
    size = GetFileSize(hf, NULL);
    if (size == 0 || size > 65536) { CloseHandle(hf); return; }
    buf = (char *)calloc(1, (size_t)size + 1);
    if (!buf) { CloseHandle(hf); return; }
    if (!ReadFile(hf, buf, size, &rd, NULL)) { free(buf); CloseHandle(hf); return; }
    CloseHandle(hf);
    buf[rd] = 0;
    p = buf;
    if ((unsigned char)p[0] == 0xEF && (unsigned char)p[1] == 0xBB) p += 3;   /* UTF-8 BOM */

    json_str(p, "expect_manufacturer", g_rules.expectMfg, sizeof(g_rules.expectMfg));
    json_str(p, "expect_name_regex", g_rules.nameRegex, sizeof(g_rules.nameRegex));
    if (json_num(p, "min_size_inch", &d)) g_rules.minSizeInch = d;
    if (json_num(p, "max_size_inch", &d)) g_rules.maxSizeInch = d;
    if (json_num(p, "max_refresh_hz", &d)) g_rules.maxRefreshHz = (int)d;
    if (json_num(p, "min_vrr_max_hz", &d)) g_rules.minVrrMaxHz = (int)d;
    if (json_num(p, "min_top_refresh_hz", &d)) g_rules.minTopRefreshHz = (int)d;
    json_bool(p, "require_hdr_static_metadata", &g_rules.requireHdr);
    json_bool(p, "require_dsc", &g_rules.requireDsc);
    json_bool(p, "require_vrr", &g_rules.requireVrr);
    json_bool(p, "require_displayid_timings", &g_rules.requireDidTimings);
    if (json_num(p, "min_srgb_coverage", &d)) g_rules.minSrgbCov = d;
    if (json_num(p, "min_p3_coverage", &d)) g_rules.minP3Cov = d;
    if (json_num(p, "min_hdr_max_lum", &d)) g_rules.minHdrLum = (int)d;
    if (json_num(p, "max_vrr_min_hz", &d)) g_rules.maxVrrMin = (int)d;
    if (json_num(p, "max_pixel_clock_mhz", &d)) g_rules.maxPclkHz = (int)d;
    json_str(p, "require_vics", g_rules.reqVics, sizeof(g_rules.reqVics));

    MultiByteToWideChar(CP_ACP, 0, g_rules.expectMfg, -1, g_rules.expectMfgW, 16);
    MultiByteToWideChar(CP_ACP, 0, g_rules.nameRegex, -1, g_rules.nameRegexW, 128);
    g_rules.loaded = TRUE;
    _tcsncpy(g_rules.path, path, MAX_PATH - 1);
    free(buf);
    (void)tmp;
}

/* 命令行 --rules <文件>；否则尝试程序目录下的 rules.json */
static void rules_autoload(const WCHAR *cmd)
{
    TCHAR path[MAX_PATH];
    if (cmd && wcsstr(cmd, L"--rules")) {
        const WCHAR *r = wcsstr(cmd, L"--rules") + 7;
        while (*r == L' ' || *r == L'\t') r++;
        if (*r) {
            int n = 0;
            if (*r == L'"') {
                r++;
                while (*r && *r != L'"' && n < MAX_PATH - 1) path[n++] = *r++;
            } else {
                while (*r && *r != L' ' && *r != L'\t' && n < MAX_PATH - 1) path[n++] = *r++;
            }
            path[n] = 0;
            if (path[0]) rules_load(path);
        }
        return;
    }
    if (GetModuleFileName(NULL, path, MAX_PATH)) {
        TCHAR *slash = _tcsrchr(path, _T('\\'));
        if (slash) _tcscpy(slash + 1, _T("rules.json"));
        else _tcscpy(path, _T("rules.json"));
        if (GetFileAttributes(path) != INVALID_FILE_ATTRIBUTES) rules_load(path);
    }
}

/* ==================================================================== */
/*  规则检查                                                            */
/* ==================================================================== */
static void edid_run_rules(const BYTE *e, DWORD len)
{
    EdidParsed *P = &g_ep;
    const BYTE *base = e;
    int i, j, k, amdTailMatched = 0;

    (void)len;

    /* FreeSync 也是 VRR 能力：没有 HDMI Forum VRR 时用厂商块区间 */
    if (!P->vrrMax && P->fsVMax) { P->vrrMin = P->fsVMin; P->vrrMax = P->fsVMax; }

    /* ---- 有效 VRR 区间：合并所有声明来源，取最宽的可信值 ----
       0xFD 的垂直/行频/像素时钟与 AMD 8 位字段都是单字节，超高刷面板无法表达上限；
       AMD 私有区（16 位小端）才是扩展上限。取“最小值的下限 + 最大值的上限”，
       这样 48-240（8 位）与 28/540（私有区）合起来就是 28-540，而普通面板结果不变。 */
    {
        int mins[8], maxs[8], nm = 0, mi, ma, t;
        if (P->rangeOk) { mins[nm] = P->vmin; maxs[nm] = P->vmax; nm++; }
        if (P->fsVMax)  { mins[nm] = P->fsVMin; maxs[nm] = P->fsVMax; nm++; }
        if (P->vrrMax)  { mins[nm] = P->vrrMin; maxs[nm] = P->vrrMax; nm++; }
        if (P->hasAmdTail) {
            if (P->amdTailByte >= 20 && P->amdTailByte <= 1000) {
                mins[nm] = P->amdTailByte; maxs[nm] = P->amdTailByte; nm++;
            }
            if (P->amdTailLe16 >= 20 && P->amdTailLe16 <= 1000) {
                mins[nm] = P->amdTailLe16; maxs[nm] = P->amdTailLe16; nm++;
            }
        }
        /* 最高已声明时序（含 DisplayID Type I）也是“能力上限”的证据：
           有的固件只更新时序表、不同步 0xFD 与厂商块，这里必须一并纳入。 */
        P->topHz = 0.0;
        for (t = 0; t < P->dtdN; t++)
            if (P->dtd[t].hz > P->topHz) P->topHz = P->dtd[t].hz;
        if (P->topHz >= 20.0 && P->topHz <= 2000.0) {
            mins[nm] = (int)(P->topHz + 0.5);
            maxs[nm] = (int)(P->topHz + 0.5);
            nm++;
        }
        if (nm > 0) {
            mi = 100000; ma = 0;
            for (t = 0; t < nm; t++) {
                if (mins[t] < mi) mi = mins[t];
                if (maxs[t] > ma) ma = maxs[t];
            }
            if (mi > 0 && mi < ma) { P->vrrEffMin = mi; P->vrrEffMax = ma; }
        }
        /* 合并后与标准字段不同：说明存在扩展值，单字节字段只是封顶 */
        if (P->vrrEffMax > 0 && (P->vmax || P->fsVMax)) {
            int declMax = P->vmax > P->fsVMax ? P->vmax : P->fsVMax;
            if (P->vrrEffMax > declMax + 0.5) {
                add_finding(SEV_WARN, _T("EDID-061"), _T("\u65f6\u5e8f\u8868 / desc[0xFD]"),
                            _T("\u9ad8\u5237\u9762\u677f\u82e5\u53ea\u66f4\u65b0\u65f6\u5e8f\u8868\u3001\u4e0d\u540c\u6b65 0xFD \u4e0e\u5382\u5546\u5757\uff0c\u4e3b\u673a\u4fa7\u53ef\u80fd\u6309\u65e7\u4e0a\u9650\u622a\u65ad\u6a21\u5f0f\u4e0e VRR \u533a\u95f4"),
                            _T("\u6709\u6548\u4e0a\u9650 %d Hz \u9ad8\u4e8e\u6807\u51c6\u5b57\u6bb5\u58f0\u660e\u7684\u4e0a\u9650 %d Hz\uff08\u5355\u5b57\u8282\u5c01\u9876\uff09"),
                            P->vrrEffMax, declMax);
            }
        }
    }

    /* ---- 结构硬规则 ---- */
    if (!P->headerOk)
        add_finding(SEV_ERR, _T("EDID-001"), _T("base[0:8]"),
                    _T("文件可能不是 EDID，或读取时被截断"),
                    _T("基础块头 8 字节不是 00 FF FF FF FF FF FF 00"));
    if (!P->csumOk) {
        int s = 0, calc;
        for (j = 0; j < 127; j++) s += base[j];
        calc = (-s) & 0xFF;
        add_finding(SEV_ERR, _T("EDID-002"), _T("base[127]"),
                    _T("最常见的 EDID 生成缺陷，刷写前必须修掉"),
                    _T("基础块校验和错误：应为 0x%02X，实际写入 0x%02X"), calc, base[127]);
    }
    if (P->extCount != P->blocks - 1) {
        if (P->extCount > P->blocks - 1)
            add_finding(SEV_ERR, _T("EDID-003"), _T("base[126]"),
                        _T("声明多于实到：读取被截断，或固件里确实缺块；缺失块内的时序无法解析"),
                        _T("基础块声明 %d 个扩展块，实际只读到 %d 个"), P->extCount, P->blocks - 1);
        else
            add_finding(SEV_WARN, _T("EDID-003"), _T("base[126]"),
                        _T("声明少于实到：多余的块会被主机忽略"),
                        _T("基础块声明 %d 个扩展块，实际读到 %d 个"), P->extCount, P->blocks - 1);
    }
    if (!P->mfgValid)
        add_finding(SEV_ERR, _T("EDID-005"), _T("base[8:10]"),
                    _T("PMP / 认证工具会直接判不合格；原始值应为三字母代码的 5bit×3 打包"),
                    _T("制造商 ID 解码后不是 3 个大写字母（原始 0x%04X）"), P->mfgRaw);
    if (P->version != 1)
        add_finding(SEV_WARN, _T("EDID-006"), _T("base[18]"), NULL,
                    _T("EDID 版本为 %d（规范为 1）"), P->version);
    if (P->revision < 3)
        add_finding(SEV_WARN, _T("EDID-007"), _T("base[19]"),
                    _T("1.3 以下缺少很多高刷 / HDMI 字段定义"),
                    _T("EDID 修订版为 %d（通行基线为 1.3 / 1.4）"), P->revision);
    if (!P->descName)
        add_finding(SEV_WARN, _T("EDID-008"), _T("base[54:126]"),
                    _T("没有型号名会增加产线 / 售后识别成本"),
                    _T("缺少显示器名描述符（0xFC）"));
    if (P->prefTiming && !P->firstDescDtd)
        add_finding(SEV_ERR, _T("EDID-009"), _T("base[24] / base[54]"),
                    _T("主机挑不到首选模式时会默认降到低分辨率"),
                    _T("置了“首选时序”位，但第 1 个描述符不是 DTD"));
    if (!P->dtdN)
        add_finding(SEV_WARN, _T("EDID-010"), _T("base/ext"),
                    _T("没有 DTD 就只能靠标准时序 / 已建立时序，主机往往只列出极少数模式"),
                    _T("没有任何有效 DTD（详细时序描述符）"));

    /* ---- DTD 逐条检查 ---- */
    for (i = 0; i < P->dtdN; i++) {
        DtdT *t = &P->dtd[i];
        if (!t->htot || !t->vtot)
            add_finding(SEV_ERR, _T("EDID-014"), _T("DTD"), NULL,
                        _T("DTD 的 htotal/vtotal 为 0（%s）"), t->name);
        if (t->hz < 1.0 || t->hz > 1000.0)
            add_finding(SEV_WARN, _T("EDID-015"), _T("DTD"),
                        _T("像素时钟与消隐量对不上，主机可能识别为无效模式"),
                        _T("DTD 计算出的刷新率异常：%s"), t->name);
        for (k = 0; k < i; k++) {
            DtdT *q = &P->dtd[k];
            if (q->ha == t->ha && q->va == t->va && q->interlaced == t->interlaced &&
                q->hz > 0 && t->hz > 0 && fabs(q->hz - t->hz) < 0.02) {
                add_finding(SEV_WARN, _T("EDID-016"), _T("DTD"),
                            _T("重复声明会浪费描述符空间"),
                            _T("重复的 DTD：%s（与第 %d 条相同）"), t->name, k + 1);
                break;
            }
        }
    }
    if (P->stdInvalid)
        add_finding(SEV_WARN, _T("EDID-017"), _T("base[38:54]"),
                    _T("未使用的标准时序必须写 01 01；写 00 00 会被判为非法编码"),
                    _T("标准时序中有 %d 个非法编码（首字节为 0x00）"), P->stdInvalid);
    if (!P->sizeH && !P->sizeV && !P->aspectMode)
        add_finding(SEV_WARN, _T("EDID-018"), _T("base[21:23]"),
                    _T("物理尺寸影响 DPI / 缩放推断"),
                    _T("屏幕尺寸为 0 且未声明宽高比"));
    if (!P->rangeOk)
        add_finding(SEV_WARN, _T("EDID-019"), _T("base[54:126]"),
                    _T("没有它就无法声明最高刷新率 / 最大像素时钟，主机侧 VRR 协商也会受影响"),
                    _T("缺少显示器范围限制描述符（0xFD）"));

    /* ---- 范围限制一致性（高刷显示器最常见的实机故障点）---- */
    amdTailMatched = 0;
    if (P->rangeOk) {
        if (P->vmin > P->vmax || P->vmin == 0 || P->vmax == 0)
            add_finding(SEV_ERR, _T("EDID-020"), _T("desc[0xFD]"), NULL,
                        _T("范围限制中的垂直刷新率区间非法：%d-%d Hz"), P->vmin, P->vmax);
        if (P->hmin > P->hmax || P->hmax == 0)
            add_finding(SEV_ERR, _T("EDID-021"), _T("desc[0xFD]"), NULL,
                        _T("范围限制中的水平频率区间非法：%d-%d kHz"), P->hmin, P->hmax);
        for (i = 0; i < P->dtdN; i++) {
            DtdT *t = &P->dtd[i];
            double pclk = t->pclkHz / 1000.0;
            if (P->maxpclk && pclk > P->maxpclk + 0.01)
                add_finding(SEV_WARN, _T("EDID-022"), _T("desc[0xFD] / DTD"),
                            _T("典型固件缺陷：模式表加了新时序但没同步抬高 max pixel clock；"
                               "主机可能因此不接受该模式（高刷点不亮的头号原因）"),
                            _T("DTD %s 的像素时钟 %.2f MHz 超过范围限制声明的 %d MHz"),
                            t->name, pclk, P->maxpclk);
            /* 0xFD 字段已达单字节上限（255）时不再报 023/024：那是封顶而非声明缺失，
               统一由 EDID-062 说明（与参考工具 edidcheck.py 口径一致） */
            if (P->vmax && P->vmax != 255 && t->hz > P->vmax + 0.5)
                add_finding(SEV_WARN, _T("EDID-023"), _T("desc[0xFD] / DTD"),
                            _T("垂直刷新率上限声明要覆盖所有已声明时序"),
                            _T("DTD %s 的刷新率 %.2f Hz 高于范围上限 %d Hz"), t->name, t->hz, P->vmax);
            /* AMD 私有区与某条已声明时序吻合：疑似扩展最大刷新率（提示，非标准字段） */
            if (P->hasAmdTail && P->amdTailLe16 >= 20 &&
                fabs(t->hz - (double)P->amdTailLe16) < 0.5) {
                amdTailMatched = 1;
                add_finding(SEV_INFO, _T("EDID-064"), _T("厂商块"),
                            _T("厂商私有字段，非标准；仅作线索，精确区间以官方工具为准"),
                            _T("AMD 厂商块私有区（偏移 13..14，16 位小端）= %d，与已声明时序 %s 吻合"),
                            P->amdTailLe16, t->name);
            }
            if (P->hmax && P->hmax != 255 && t->hkhz > P->hmax + 1)
                add_finding(SEV_WARN, _T("EDID-024"), _T("desc[0xFD] / DTD"),
                            _T("行频上限声明要覆盖所有已声明时序"),
                            _T("DTD %s 的行频 %.1f kHz 高于范围上限 %d kHz"), t->name, t->hkhz, P->hmax);
        }
    }

    /* ---- 接口一致性 ---- */
    if (P->digital) {
        if (P->ifCode == 0)
            add_finding(SEV_WARN, _T("EDID-025"), _T("base[20]"),
                        _T("会降低某些主机的兼容判定准确性"),
                        _T("数字输入，但接口类型为“未定义”"));
        if (P->ifCode == 5 && !P->hasDid)
            add_finding(SEV_INFO, _T("EDID-026"), _T("base[20]"),
                        _T("DisplayPort 显示器通常会带 DisplayID 扩展块来声明扩展时序"),
                        _T("DisplayPort 输入，但未提供 DisplayID 扩展块"));
    }

    /* ---- VRR / DSC 与范围限制的一致性 ---- */
    if (P->vrrMax && P->rangeOk && P->vmax && P->vrrMax > P->vmax)
        add_finding(SEV_WARN, _T("EDID-042"), _T("CTA / desc[0xFD]"),
                    _T("VRR 上限通常应包含在范围限制上限内，否则主机可能拒绝开启 VRR"),
                    _T("VRR 上限 %d Hz 高于范围限制上限 %d Hz"), P->vrrMax, P->vmax);
    if (P->vrrMin && P->vrrMax && P->vrrMin >= P->vrrMax)
        add_finding(SEV_ERR, _T("EDID-044"), _T("CTA"), NULL,
                    _T("VRR 区间非法：%d-%d Hz"), P->vrrMin, P->vrrMax);

    /* ---- 链路带宽 vs 最高时序（8bpc）---- */
    {
        double cap = 0.0, worst = 0.0, need8, need10;
        const TCHAR *worstName = _T("-");
        for (i = 0; i < P->dtdN; i++)
            if (P->dtd[i].pclkHz / 1000.0 > worst) {
                worst = P->dtd[i].pclkHz / 1000.0;
                worstName = P->dtd[i].name;
            }
        /* HDMI 接口：VSDB 声明的 Max_TMDS_Clock / Max_FRL_Rate 才是链路能力。
           TMDS 每时钟 3 条数据线、每条 10 bit 符号（8b/10b），
           所以 600MHz 对应 600×3×10 = 18 Gbps（旧版漏了 ×10，少算一个数量级）。 */
        if (P->ifCode == 2 || P->ifCode == 3) {
            if (P->maxFrl) cap = 4.0 * P->maxFrl * 16.0 / 18.0;
            else if (P->maxTmds) cap = P->maxTmds * 30.0 / 1000.0;
        }
        if (cap > 0 && worst > 0) {
            need8 = worst * 24.0 / 1000.0;
            need10 = worst * 30.0 / 1000.0;
            if (need8 > cap)
                add_finding(SEV_WARN, _T("EDID-045"), _T("DTD / 厂商块"),
                            P->hasDsc ? _T("EDID 中已声明 DSC，请确认主机确实启用了 DSC")
                                      : _T("HDMI 链路能力取自 VSDB 的 Max_TMDS_Clock / HF-SCDB 的 Max_FRL_Rate；若产品宣称该模式，需要在 EDID 中声明 DSC 或提高接口能力"),
                            _T("最高时序 %s 需约 %.1f Gbps(8bpc) / %.1f Gbps(10bpc)，"
                               "超出链路能力约 %.1f Gbps"), worstName, need8, need10, cap);
        } else if (worst > 0 && P->ifCode != 2 && P->ifCode != 3 &&
                   worst * 24.0 / 1000.0 > 17.28) {
            /* DisplayPort / DVI：链路速率不在 EDID 里，只提示需求，不替主机下结论 */
            add_finding(SEV_INFO, _T("EDID-045"), _T("DTD"),
                        g_nvAdvice[0] ? g_nvAdvice
                                      : _T("DP/DVI 的链路速率与 DSC 都写在 DPCD 而不在 EDID：参考 DP1.2(HBR2 4lane)≈17.3 / "
                                           "DP1.4(HBR3 4lane)≈25.9 / HBR3 2lane≈13.0 Gbps；USB-C / DP Alt Mode 常见只有 2~4 lane "
                                           "且与 USB 共享带宽，更需要 DSC；请以显示器规格/OSD 与线材/扩展坞能力为准"),
                        _T("最高时序 %s 需约 %.1f Gbps(8bpc)，超出 DP1.2 的约 17.3 Gbps，请确认接口版本与 DSC 声明"),
                        worstName, worst * 24.0 / 1000.0);
        }
    }

    if (P->vicUnknown)
        add_finding(SEV_INFO, _T("EDID-034"), _T("CTA"),
                    _T("只影响本工具的模式推断，不影响显示器本身"),
                    _T("视频数据块含 %d 处未内置名称的 VIC"), P->vicUnknown);

    /* ---- 主机侧实测：色深 / HDR 与 EDID 声明是否一致 ---- */
    if (link_measured() && g_nvLink.bpc) {
        int curBits = 0, declBits = 0;
        switch (g_nvLink.bpc) {
        case 1: curBits = 6; break;
        case 2: curBits = 8; break;
        case 3: curBits = 10; break;
        case 4: curBits = 12; break;
        case 5: curBits = 16; break;
        default: break;
        }
        if (P->depthCode >= 1 && P->depthCode <= 6) declBits = 4 + P->depthCode * 2;
        if (curBits && declBits && curBits < declBits)
            add_finding(SEV_INFO, _T("EDID-076"), _T("链路 / 系统"),
                        _T("EDID 声明的是面板能力上限；当前链路色深更低常见于带宽不足、DSC 开启、线材/扩展坞限制，或 HDR 未开"),
                        _T("EDID 声明 %d bpc，但当前链路实测只有 %d bpc（色深被降级）"),
                        declBits, curBits);
    }
    if (P->hasHdr && P->acValid && !P->acEnabled)
        add_finding(SEV_INFO, _T("EDID-077"), _T("系统"),
                    _T("EDID 的 HDR 声明只代表面板支持，能否用取决于 Windows 的“使用 HDR”开关与内容"),
                    _T("EDID 声明 HDR 静态元数据，但系统当前未开启 HDR"));

    /* ---- 公司规则文件（--rules / rules.json）---- */    if (g_rules.loaded) {
        double diagIn = 0.0;
        if (P->sizeH > 0 && P->sizeV > 0)
            diagIn = sqrt((double)P->sizeH * P->sizeH + (double)P->sizeV * P->sizeV) / 2.54;

        if (g_rules.expectMfg[0] && _tcsicmp(P->mfg, g_rules.expectMfgW) != 0)
            add_finding(SEV_ERR, _T("EDID-046"), _T("base[8:10]"),
                        _T("厂商代码取自公司规则文件；与实物不符时先确认是否贴错/刷错固件"),
                        _T("厂商代码为 %hs，与公司规则 %hs 不符"), P->mfg, g_rules.expectMfg);

        if (g_rules.nameRegexW[0]) {
            TCHAR nm[160];
            _tcscpy(nm, P->name);
            if (!nm[0])
                add_finding(SEV_ERR, _T("EDID-047"), _T("base[54:126]"),
                            _T("规则要求型号名匹配，但 EDID 里没有 0xFC 名称描述符"),
                            _T("规则要求型号名匹配，但 EDID 中没有名称描述符"));
            else if (!simple_regex(g_rules.nameRegexW, nm))
                add_finding(SEV_ERR, _T("EDID-047"), _T("base[54:126]"),
                            _T("正则只支持 ^ $ .* 与字面量（不区分大小写）"),
                            _T("型号名 %s 不匹配公司规则 %s"), nm, g_rules.nameRegexW);
        }

        if (g_rules.minSizeInch > 0 && diagIn > 0 && diagIn < g_rules.minSizeInch)
            add_finding(SEV_ERR, _T("EDID-048"), _T("base[21:23]"),
                        _T("按 EDID 声明尺寸换算（实际以实物为准）"),
                        _T("面板对角尺寸 %.1f 英寸小于要求 %.1f"), diagIn, g_rules.minSizeInch);
        if (g_rules.maxSizeInch > 0 && diagIn > 0 && diagIn > g_rules.maxSizeInch)
            add_finding(SEV_ERR, _T("EDID-049"), _T("base[21:23]"),
                        _T("按 EDID 声明尺寸换算（实际以实物为准）"),
                        _T("面板对角尺寸 %.1f 英寸大于要求 %.1f"), diagIn, g_rules.maxSizeInch);

        if (g_rules.requireHdr && !P->hasHdr)
            add_finding(SEV_ERR, _T("EDID-039"), _T("ext"),
                        _T("规则要求声明 HDR 静态元数据块（CTA 扩展标签 0x06）"),
                        _T("规则要求 HDR 静态元数据块，但未找到"));
        if (g_rules.requireDsc && !P->hasDsc)
            add_finding(SEV_ERR, _T("EDID-040"), _T("ext"),
                        _T("HDMI 侧看 HF-SCDB 的 DSC 位；DisplayPort 的 DSC 写在 DPCD，EDID 里可能没有"),
                        _T("规则要求 DSC 能力声明，但 EDID 中未找到"));
        if (g_rules.requireVrr && !(P->vrrMax || P->hasFreeSync))
            add_finding(SEV_ERR, _T("EDID-041"), _T("ext"),
                        _T("规则要求可变刷新率：需要 HDMI Forum VRR 或 AMD FreeSync 区间"),
                        _T("规则要求 VRR，但未找到 HF-VSDB VRR 或 FreeSync 区间"));
        if (g_rules.requireDidTimings && P->didType1 == 0)
            add_finding(SEV_ERR, _T("EDID-071"), _T("扩展块"),
                        _T("240Hz 以上的型号通常只在 DisplayID Type I 里声明真实最高模式"),
                        _T("规则要求用 DisplayID Type I 声明时序，但未解析到任何 Type I 时序"));
        if (g_rules.minVrrMaxHz > 0 && P->vrrEffMax > 0 && P->vrrEffMax < g_rules.minVrrMaxHz)
            add_finding(SEV_ERR, _T("EDID-043"), _T("厂商块 / desc[0xFD]"),
                        _T("有效 VRR 上限取自各来源最宽值"),
                        _T("VRR 上限 %d Hz 低于公司要求 %d Hz"), P->vrrEffMax, g_rules.minVrrMaxHz);
        if (g_rules.minTopRefreshHz > 0 && P->topHz > 0 &&
            P->topHz < g_rules.minTopRefreshHz - 0.5)
            add_finding(SEV_ERR, _T("EDID-070"), _T("时序表"),
                        _T("高刷型号发版前需确认最高模式已进 EDID（含 DisplayID 时序，不只 CTA DTD）"),
                        _T("已声明最高刷新率 %.2f Hz 低于要求 %d Hz"),
                        P->topHz, g_rules.minTopRefreshHz);
        /* 色域覆盖率（EDID 色度坐标算出的三角形面积比，按 sRGB/DCI-P3 分别判） */
        if (g_rules.minSrgbCov > 0 && P->gamutCov[0] > 0 && P->gamutCov[0] < g_rules.minSrgbCov)
            add_finding(SEV_ERR, _T("EDID-078"), _T("色域坐标"),
                        _T("覆盖率按 EDID 色度坐标计算，与实测仪器可能存在偏差"),
                        _T("sRGB 覆盖率 %.1f%% 低于公司要求 %.1f%%"), P->gamutCov[0], g_rules.minSrgbCov);
        if (g_rules.minP3Cov > 0 && P->gamutCov[1] > 0 && P->gamutCov[1] < g_rules.minP3Cov)
            add_finding(SEV_ERR, _T("EDID-078"), _T("色域坐标"),
                        _T("覆盖率按 EDID 色度坐标计算，与实测仪器可能存在偏差"),
                        _T("DCI-P3 覆盖率 %.1f%% 低于公司要求 %.1f%%"), P->gamutCov[1], g_rules.minP3Cov);
        if (g_rules.minHdrLum > 0 && P->hasHdr && P->hdrMaxLum < g_rules.minHdrLum)
            add_finding(SEV_ERR, _T("EDID-079"), _T("HDR 静态元数据"),
                        _T("亮度按 CTA 公式由码值换算（50×2^(码/32)），与实际测量有差异"),
                        _T("HDR 最大亮度 %.0f nits 低于公司要求 %d nits"), P->hdrMaxLum, g_rules.minHdrLum);
        if (g_rules.maxVrrMin > 0 && P->vrrEffMin > 0 && P->vrrEffMin > g_rules.maxVrrMin)
            add_finding(SEV_WARN, _T("EDID-082"), _T("厂商块 / desc[0xFD]"),
                        _T("VRR 下限过高会缩小可用范围（低帧率需靠 LFC 补偿）"),
                        _T("VRR 下限 %d Hz 高于公司允许的 %d Hz"), P->vrrEffMin, g_rules.maxVrrMin);
        if (g_rules.maxPclkHz > 0 && P->maxpclk > g_rules.maxPclkHz)
            add_finding(SEV_WARN, _T("EDID-081"), _T("desc[0xFD]"),
                        _T("公司规则限制该型号的像素时钟上限"),
                        _T("0xFD 最大像素时钟 %d MHz 超过规则上限 %d MHz"), P->maxpclk, g_rules.maxPclkHz);
        if (g_rules.reqVics[0]) {          /* 必备 VIC 列表 */
            int need[32], nneed = 0, vi;
            const char *q = g_rules.reqVics;
            while (*q && nneed < 32) {
                while (*q == ' ' || *q == ',') q++;
                if (*q >= '0' && *q <= '9') {
                    need[nneed++] = atoi(q);
                    while (*q >= '0' && *q <= '9') q++;
                } else break;
            }
            for (vi = 0; vi < nneed; vi++) {
                int found = 0, k2;
                for (k2 = 0; k2 < P->vicN; k2++) if (P->vicList[k2] == need[vi]) { found = 1; break; }
                if (!found)
                    add_finding(SEV_ERR, _T("EDID-080"), _T("CTA / 视频数据块"),
                                _T("必备 VIC 缺失会导致该模式在部分主机上不出现在模式列表"),
                                _T("缺少公司要求的 VIC %d"), need[vi]);
            }
        }
        if (g_rules.maxRefreshHz > 0 && P->topHz > g_rules.maxRefreshHz + 0.5)
            add_finding(SEV_WARN, _T("EDID-050"), _T("DTD"),
                        _T("公司规则给该型号设了刷新率上限"),
                        _T("最高刷新率 %.1f Hz 高于规则上限 %d Hz"),
                        P->topHz, g_rules.maxRefreshHz);
    }

    /* ---- 增强项：读取来源 / GPU 标识 / 系统对照 ---- */    if (g_srcN >= 2 && !g_srcConsistent)
        add_finding(SEV_ERR, _T("EDID-051"), _T("读取来源"),
                    _T("不同来源（注册表 / WMI）基础块不一致，说明其中一路读到了别的显示器或缓存了旧数据"),
                    _T("%d 路来源读到的 EDID 基础块不一致"), g_srcN);
    if (P->gpuValid) {
        if (!gpu_mfg_match(P->gpuMfg, P->mfgRaw) || P->gpuProd != P->prod)
            add_finding(SEV_ERR, _T("EDID-052"), _T("base[8:11]"),
                        _T("GPU 上报的 EDID 标识来自显示链路本身；不一致通常说明读到的 EDID 不属于所选显示器"),
                        _T("GPU 上报 EDID 标识 %04X:0x%04X，与解析结果 %04X:0x%04X 不一致"),
                        P->gpuMfg, P->gpuProd, P->mfgRaw, P->prod);
        if (P->gpuName[0] && P->name[0] && _tcsicmp(P->gpuName, P->name) != 0)
            add_finding(SEV_INFO, _T("EDID-053"), _T("desc[0xFC]"),
                        _T("名称只是标识差异，一般不影响显示，产线核对时要注意"),
                        _T("GPU 上报显示器名 “%s” 与 EDID 名称描述符 “%s” 不一致"),
                        P->gpuName, P->name);
    }
    /* ---- 高刷面板：单字节封顶说明（提示，不是缺陷） ---- */
    if (P->vmin || P->vmax || P->hmax || P->maxpclk) {
        TCHAR cl[160];
        cl[0] = 0;
        if (P->vmax == 255) _tcscat(cl, _T("\u5782\u76f4\u5237\u65b0\u7387 "));
        if (P->hmax == 255) _tcscat(cl, _T("\u884c\u9891 "));
        if (P->maxpclk == 2550) _tcscat(cl, _T("\u50cf\u7d20\u65f6\u949f "));
        if (cl[0]) {
            size_t L = _tcslen(cl);
            if (L > 0 && cl[L - 1] == _T(' ')) cl[L - 1] = 0;
            add_finding(SEV_INFO, _T("EDID-062"), _T("desc[0xFD]"),
                        _T("\u5355\u5b57\u8282\u5b57\u6bb5\u8868\u793a\u201c\u4e0d\u5c0f\u4e8e\u201d\u800c\u975e\u7cbe\u786e\u4e0a\u9650\uff1b\u4e3b\u673a\u9700\u4ee5\u65f6\u5e8f\u8868 / DisplayID / \u5382\u5546\u5757\u4e3a\u51c6"),
                        _T("0xFD \u4e2d%s\u5df2\u8fbe\u5355\u5b57\u8282\u4e0a\u9650\uff08\u8868\u793a\u201c\u4e0d\u5c0f\u4e8e\u201d\uff09"), cl);
        }
    }

    /* ---- 高刷面板：AMD 私有区疑似扩展最大刷新率（提示，非标准字段） ---- */
    if (!amdTailMatched && P->hasAmdTail && P->amdTailLe16 >= 20 && P->amdTailLe16 <= 1000 &&
        P->amdTailLe16 > P->fsVMax && P->amdTailLe16 > P->vmax)
        add_finding(SEV_INFO, _T("EDID-064"), _T("\u5382\u5546\u5757"),
                    _T("\u5382\u5546\u79c1\u6709\u5b57\u6bb5\uff0c\u975e\u6807\u51c6\uff1b\u4ec5\u4f5c\u7ebf\u7d22\uff0c\u7cbe\u786e\u533a\u95f4\u4ee5\u5b98\u65b9\u5de5\u5177\u4e3a\u51c6"),
                    _T("AMD \u5382\u5546\u5757\u79c1\u6709\u533a\uff08\u504f\u79fb 13..14\uff0c16 \u4f4d\u5c0f\u7aef\uff09= %d\uff0c\u7591\u4f3c\u6269\u5c55\u6700\u5927\u5237\u65b0\u7387"),
                    P->amdTailLe16);

    /* ---- 新增：FreeSync 厂商块一致性 ---- */
    if (P->hasFreeSync) {
        if (!P->fsVMax)
            add_finding(SEV_INFO, _T("EDID-058"), _T("厂商块 payload[5..6]"),
                        _T("本工具只解读与 0xFD 声明相符、物理合理的区间，其余字节按原始值列出"),
                        _T("AMD FreeSync 厂商块存在，但未能读出可信的垂直区间"));
        else {
            if (P->fsVMin >= P->fsVMax || P->fsVMin < 20 || P->fsVMax > 1000)
                add_finding(SEV_ERR, _T("EDID-058"), _T("厂商块 payload[5..6]"), NULL,
                            _T("FreeSync 垂直区间非法：%d-%d Hz"), P->fsVMin, P->fsVMax);
            else if (P->rangeOk && (P->fsVMin != P->vmin || P->fsVMax != P->vmax))
                add_finding(SEV_WARN, _T("EDID-057"), _T("厂商块 / desc[0xFD]"),
                            _T("FreeSync 区间与 0xFD 范围限制不一致时，主机侧 VRR 协商可能被拒"),
                            _T("FreeSync 区间 %d-%d Hz 与 0xFD 声明的 %d-%d Hz 不一致"),
                            P->fsVMin, P->fsVMax, P->vmin, P->vmax);
        }
    }

    P->has640 = edid_contains(640, 480, 60) ? TRUE : FALSE;
    if (!P->has640)
        add_finding(SEV_WARN, _T("EDID-054"), _T("base/ext"),
                    _T("BIOS / 安全模式 / 部分采集卡依赖 640x480@60"),
                    _T("未声明 640x480@60 安全模式"));
    {
        DtdT *pref = NULL;
        for (i = 0; i < P->dtdN; i++)
            if (P->dtd[i].ha && P->dtd[i].va) { pref = &P->dtd[i]; break; }
        if (pref) {
            P->prefInSys = sys_has_mode(pref->ha, pref->va, (DWORD)(pref->hz + 0.5));
            P->prefResInSys = sys_has_res(pref->ha, pref->va);
            /* 文件模式下系统模式列表属于本机显示器，与文件未必对应，不做该判定 */
            if (!P->prefInSys && !g_edidFile[0])
                add_finding(SEV_WARN, _T("EDID-055"), _T("DTD / 系统模式"),
                            P->prefResInSys ? _T("该分辨率有其它刷新率，但首选刷新率缺失")
                                            : _T("系统完全没有该分辨率，切换时可能回退"),
                            _T("系统模式列表中没有首选时序 %s"), pref->name);
        }
    }
    {
        int t = 0, m = 0;
        for (i = 0; i < g_nmodes; i++)
            if (row_checked(i)) {
                t++;
                if (!edid_contains(g_modes[i].w, g_modes[i].h, g_modes[i].freq)) m++;
            }
        P->selTotal = t;
        P->selUndeclared = m;
        if (m && !g_edidFile[0])
            add_finding(SEV_WARN, _T("EDID-056"), _T("列表勾选"),
                        _T("这类模式是显卡自造时序，切换可能黑屏 / 回退，属重点观察对象"),
                        _T("本轮勾选 %d 组中有 %d 组 EDID 未声明"), t, m);
    }
    for (i = 0; i < g_edidCount; i++)
        if (!sys_has_mode(g_edid[i].w, g_edid[i].h, g_edid[i].freq)) P->edidUnprovided++;
    for (i = 0; i < g_allCount; i++)
        if (!edid_contains(g_all[i].w, g_all[i].h, g_all[i].freq)) P->sysUndeclared++;
}

/* ==================================================================== */
/*  GPU 侧 EDID 标识（核对“读到的 EDID 是否属于所选显示器”）              */
/* ==================================================================== */
static BOOL edid_gpu_ids(WORD *mfg, WORD *prod, TCHAR *friendly, int cch)
{
    const char *dev = sel_dev();
    WCHAR devW[32] = {0};
    DWORD flagsArr[2];
    int fi;

    *mfg = 0; *prod = 0;
    if (friendly && cch > 0) friendly[0] = 0;
    if (dev) MultiByteToWideChar(CP_ACP, 0, dev, -1, devW, 32);

    flagsArr[0] = QDC_ONLY_ACTIVE_PATHS;
    flagsArr[1] = QDC_ONLY_ACTIVE_PATHS | QDC_VIRTUAL_MODE_AWARE;
    for (fi = 0; fi < 2; fi++) {
        UINT32 np = 0, nm = 0, i;
        DISPLAYCONFIG_PATH_INFO *paths;
        DISPLAYCONFIG_MODE_INFO *modes;
        if (GetDisplayConfigBufferSizes(flagsArr[fi], &np, &nm) != 0) continue;
        paths = (DISPLAYCONFIG_PATH_INFO *)calloc(np, sizeof(*paths));
        modes = (DISPLAYCONFIG_MODE_INFO *)calloc(nm, sizeof(*modes));
        if (paths && modes && QueryDisplayConfig(flagsArr[fi], &np, paths, &nm, modes, NULL) == 0) {
            for (i = 0; i < np; i++) {
                DISPLAYCONFIG_PATH_INFO *p = &paths[i];
                DISPLAYCONFIG_SOURCE_DEVICE_NAME sn;
                DISPLAYCONFIG_TARGET_DEVICE_NAME tn;
                if (!(p->flags & DISPLAYCONFIG_PATH_ACTIVE)) continue;
                ZeroMemory(&sn, sizeof(sn));
                sn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_SOURCE_NAME;
                sn.header.size = sizeof(sn);
                sn.header.adapterId = p->sourceInfo.adapterId;
                sn.header.id = p->sourceInfo.id;
                if (DisplayConfigGetDeviceInfo(&sn.header) != 0) continue;
                if (devW[0] && _wcsicmp(sn.viewGdiDeviceName, devW) != 0) continue;
                ZeroMemory(&tn, sizeof(tn));
                tn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_TARGET_NAME;
                tn.header.size = sizeof(tn);
                tn.header.adapterId = p->targetInfo.adapterId;
                tn.header.id = p->targetInfo.id;
                if (DisplayConfigGetDeviceInfo(&tn.header) != 0) continue;
                if (!tn.flags.edidIdsValid) continue;
                *mfg = tn.edidManufactureId;
                *prod = tn.edidProductCodeId;                if (friendly && cch > 0 && tn.monitorFriendlyDeviceName[0])
                    XSNPRINTF(friendly, cch, _T("%s"), tn.monitorFriendlyDeviceName);
                free(paths); free(modes);
                return TRUE;
            }
        }
        free(paths); free(modes);
    }
    return FALSE;
}

/* ==================================================================== */
/*  色域计算（按 EDID 色度坐标求交面积，非实测）                          */
/* ==================================================================== */
static double tri_area2(const double a[2], const double b[2], const double c[2])
{
    return fabs((b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1])) * 0.5;
}

static double poly_area2(const double *p, int n)
{
    double s = 0.0;
    int i;
    if (n < 3) return 0.0;
    for (i = 0; i < n; i++) {
        const double *a = p + 2 * i, *b = p + 2 * ((i + 1) % n);
        s += a[0] * b[1] - b[0] * a[1];
    }
    return fabs(s) * 0.5;
}

/* Sutherland–Hodgman：用三角形 t（已规整为逆时针）裁剪多边形 subj */
static int clip_tri(const double *subj, int ns, const double t[3][2], double *out)
{
    double b1[16], b2[16];
    int i, k, m = ns;
    if (ns < 3 || ns > 8) return 0;
    for (i = 0; i < ns * 2; i++) b1[i] = subj[i];
    for (k = 0; k < 3 && m > 0; k++) {
        const double *a = t[k], *b = t[(k + 1) % 3];
        double ex = b[0] - a[0], ey = b[1] - a[1];
        int n = 0;
        for (i = 0; i < m; i++) {
            double px = b1[2 * i], py = b1[2 * i + 1];
            double qx = b1[2 * ((i + 1) % m)], qy = b1[2 * ((i + 1) % m) + 1];
            double sp = ex * (py - a[1]) - ey * (px - a[0]);
            double sq = ex * (qy - a[1]) - ey * (qx - a[0]);
            if (sp >= 0.0 && n < 8) { b2[2 * n] = px; b2[2 * n + 1] = py; n++; }
            if (((sp > 0.0 && sq < 0.0) || (sp < 0.0 && sq > 0.0)) && n < 8) {
                double tt = sp / (sp - sq);
                b2[2 * n] = px + tt * (qx - px);
                b2[2 * n + 1] = py + tt * (qy - py);
                n++;
            }
        }
        for (i = 0; i < n * 2; i++) b1[i] = b2[i];
        m = n;
    }
    for (i = 0; i < m * 2; i++) out[i] = b1[i];
    return m;
}

/* 覆盖率 = 显示器三角与被测色空间三角的交集面积 / 被测三角面积 */
static double gamut_cover(const double disp[3][2], const double tgt[3][2])
{
    double t[3][2], out[16];
    int i, m;
    double sa = (tgt[1][0] - tgt[0][0]) * (tgt[2][1] - tgt[0][1]) -
                (tgt[2][0] - tgt[0][0]) * (tgt[1][1] - tgt[0][1]);
    for (i = 0; i < 3; i++) { t[i][0] = tgt[i][0]; t[i][1] = tgt[i][1]; }
    if (sa < 0.0) { t[1][0] = tgt[2][0]; t[1][1] = tgt[2][1]; t[2][0] = tgt[1][0]; t[2][1] = tgt[1][1]; }
    m = clip_tri(&disp[0][0], 3, t, out);
    if (m < 3) return 0.0;
    return poly_area2(out, m) / tri_area2(tgt[0], tgt[1], tgt[2]);
}

static void gamut_eval(const double R[2], const double G[2], const double B[2], EdidParsed *P)
{
    static const double tg[4][3][2] = {
        { { 0.640, 0.330 }, { 0.300, 0.600 }, { 0.150, 0.060 } },   /* sRGB */
        { { 0.680, 0.320 }, { 0.265, 0.690 }, { 0.150, 0.060 } },   /* DCI-P3 */
        { { 0.640, 0.330 }, { 0.210, 0.710 }, { 0.150, 0.060 } },   /* AdobeRGB */
        { { 0.708, 0.292 }, { 0.170, 0.797 }, { 0.131, 0.046 } }    /* BT.2020 */
    };
    double disp[3][2];
    int i;
    disp[0][0] = R[0]; disp[0][1] = R[1];
    disp[1][0] = G[0]; disp[1][1] = G[1];
    disp[2][0] = B[0]; disp[2][1] = B[1];
    P->gamutArea = tri_area2(R, G, B);
    for (i = 0; i < 4; i++) {
        double ta = tri_area2(tg[i][0], tg[i][1], tg[i][2]);
        P->gamutVol[i] = (ta > 0.0) ? P->gamutArea / ta : 0.0;
        P->gamutCov[i] = gamut_cover(disp, tg[i]);
    }
}

/* ==================================================================== */
/*  Windows 侧状态：HDR 高级色彩 与 HDCP（OPM）                           */
/* ==================================================================== */
/* OPM 信息 GUID 值取自官方 Windows SDK 的 opmapi.h（用 static const，避免与导入库符号冲突） */
static const GUID G_OPM_GET_CONNECTOR_TYPE =
    { 0x81d0bfd5, 0x6afe, 0x48c2, { 0x99, 0xc0, 0x95, 0xa0, 0x8f, 0x97, 0xc5, 0xda } };
static const GUID G_OPM_GET_SUPPORTED_PROTECTION_TYPES =
    { 0x38f2a801, 0x9a6c, 0x48bb, { 0x91, 0x07, 0xb6, 0x69, 0x6e, 0x6f, 0x17, 0x97 } };
static const GUID G_OPM_GET_ACTUAL_PROTECTION_LEVEL =
    { 0x1957210a, 0x7766, 0x452a, { 0xb9, 0x9a, 0xd2, 0x7a, 0xed, 0x54, 0xf0, 0x3a } };
static const GUID G_OPM_GET_OUTPUT_HARDWARE_PROTECTION_SUPPORT =
    { 0x3b129589, 0x2af8, 0x4ef0, { 0x96, 0xa2, 0x70, 0x4a, 0x84, 0x5a, 0x21, 0x8e } };

/* 连接器类型与保护类型位（同样取自官方 SDK 头文件） */
#define OPMX_CONN_VGA            0
#define OPMX_CONN_SVIDEO         1
#define OPMX_CONN_COMPOSITE      2
#define OPMX_CONN_COMPONENT      3
#define OPMX_CONN_DVI            4
#define OPMX_CONN_HDMI           5
#define OPMX_CONN_LVDS           6
#define OPMX_CONN_D_JPN          8
#define OPMX_CONN_SDI            9
#define OPMX_CONN_DP_EXTERNAL    10
#define OPMX_CONN_DP_EMBEDDED    11
#define OPMX_CONN_UDI_EXTERNAL   12
#define OPMX_CONN_UDI_EMBEDDED   13
#define OPMX_CONN_RESERVED       14
#define OPMX_CONN_MIRACAST       15
#define OPMX_PROT_COPP_HDCP      0x1u
#define OPMX_PROT_ACP            0x2u
#define OPMX_PROT_CGMSA          0x4u
#define OPMX_PROT_HDCP           0x8u
#define OPMX_PROT_DPCP           0x10u
#define OPMX_PROT_TE_HDCP        0x20u

static const TCHAR *opm_conn_name(int t)
{
    switch (t) {
    case OPMX_CONN_VGA: return _T("VGA");
    case OPMX_CONN_SVIDEO: return _T("S-Video");
    case OPMX_CONN_COMPOSITE: return _T("Composite");
    case OPMX_CONN_COMPONENT: return _T("Component");
    case OPMX_CONN_DVI: return _T("DVI");
    case OPMX_CONN_HDMI: return _T("HDMI");
    case OPMX_CONN_LVDS: return _T("LVDS(内置)");
    case OPMX_CONN_D_JPN: return _T("D-JPN");
    case OPMX_CONN_SDI: return _T("SDI");
    case OPMX_CONN_DP_EXTERNAL: return _T("DisplayPort(外接)");
    case OPMX_CONN_DP_EMBEDDED: return _T("DisplayPort(内置)");
    case OPMX_CONN_UDI_EXTERNAL: return _T("UDI(外接)");
    case OPMX_CONN_UDI_EMBEDDED: return _T("UDI(内置)");
    case OPMX_CONN_MIRACAST: return _T("Miracast");
    }
    return _T("未知/其它");
}

static HRESULT opm_ask(IOPMVideoOutput *o, const GUID *g, const ULONG *in, ULONG inlen,
                       OPM_REQUESTED_INFORMATION *ri)
{
    OPM_COPP_COMPATIBLE_GET_INFO_PARAMETERS cp;
    OPM_GET_INFO_PARAMETERS op;
    HRESULT hr;
    int i;
    ZeroMemory(&cp, sizeof(cp));
    for (i = 0; i < OPM_128_BIT_RANDOM_NUMBER_SIZE; i++)
        cp.rnRandomNumber.abRandomNumber[i] = (BYTE)(rand() & 0xFF);
    cp.guidInformation = *g;
    cp.ulSequenceNumber = 1;
    cp.cbParametersSize = inlen;
    if (in && inlen) memcpy(cp.abParameters, in, inlen);
    ZeroMemory(ri, sizeof(*ri));
    hr = o->lpVtbl->COPPCompatibleGetInformation(o, &cp, ri);
    if (SUCCEEDED(hr)) return hr;

    ZeroMemory(&op, sizeof(op));
    for (i = 0; i < OPM_128_BIT_RANDOM_NUMBER_SIZE; i++)
        op.rnRandomNumber.abRandomNumber[i] = (BYTE)(rand() & 0xFF);
    op.guidInformation = *g;
    op.ulSequenceNumber = 2;
    op.cbParametersSize = inlen;
    if (in && inlen) memcpy(op.abParameters, in, inlen);
    ZeroMemory(ri, sizeof(*ri));
    return o->lpVtbl->GetInformation(o, &op, ri);
}

/* 查询 HDCP：连接器类型 / 支持的保护类型 / HDCP 当前状态 / 硬件保护 */
/* 显示适配器摘要：虚拟/软件适配器（远程、模拟器）常让 OPM 报“驱动内部错误” */
static void adapters_text(TCHAR *out, int cch)
{
    DISPLAY_DEVICEW dd;
    int i, real = 0, virt = 0, listed = 0;
    TCHAR names[160] = _T("");
    for (i = 0; ; i++) {
        ZeroMemory(&dd, sizeof(dd));
        dd.cb = sizeof(dd);
        if (!EnumDisplayDevicesW(NULL, i, &dd, 0)) break;
        if (!(dd.StateFlags & DISPLAY_DEVICE_ATTACHED_TO_DESKTOP) &&
            !(dd.StateFlags & DISPLAY_DEVICE_MIRRORING_DRIVER)) continue;
        if (wcsstr(dd.DeviceID, L"PCI\\") || wcsstr(dd.DeviceID, L"PCI\\VEN")) {
            real++;
        } else {
            virt++;
            if (listed < 2) {
                if (names[0]) _tcscat(names, _T("\u3001"));
                _tcsncat(names, dd.DeviceString, 60);
                listed++;
            }
        }
    }
    if (virt)
        XSNPRINTF(out, cch, _T("\u672c\u673a\u663e\u793a\u9002\u914d\u5668 %d \u4e2a\uff08\u5176\u4e2d\u865a\u62df/\u8f6f\u4ef6 %d \u4e2a\uff1a%s\uff09\u2192 \u8fd9\u7c7b\u6df7\u5408\u663e\u793a\u6808\u4e0b OPM \u5e38\u62a5\u201c\u9a71\u52a8\u5185\u90e8\u9519\u8bef\u201d"),
                real + virt, virt, names);
    else if (real)
        XSNPRINTF(out, cch, _T("\u672c\u673a\u663e\u793a\u9002\u914d\u5668 %d \u4e2a\uff08\u5747\u4e3a PCI \u771f\u5b9e\u663e\u5361\uff09"), real);
    else
        out[0] = 0;
}

/* OPM 失败码翻译：观测到的 0xC02625xx 与官方 0xC01E05xx 相差恒定 0x82000，
   低字节一一对应，故按低字节给出人类可读原因（推断，仅供定位用）。 */
static const TCHAR *opm_status_name(long hr)
{
    static TCHAR buf[160];
    unsigned u = (unsigned)hr;
    unsigned fam = u & 0xFFFF0000u;
    buf[0] = 0;
    /* 只有 0xC02625xx / 0xC01E05xx 这一族才是 OPM 状态（低字节一一对应，
       依据：本机 0xC0262500 / 0xC026251E 与同事机 0xC026251F，与官方 0xC01E05xx 相差恒定 0x82000） */
    if (fam == 0xC0260000u || fam == 0xC01E0000u) {
        const TCHAR *n = NULL;
        switch (u & 0xFF) {
        case 0x00: n = _T("OPM \u4e0d\u53d7\u652f\u6301"); break;
        case 0x05: n = _T("\u6ca1\u6709\u53d7\u4fdd\u62a4\u7684\u8f93\u51fa"); break;
        case 0x0B: case 0x1E: n = _T("\u9a71\u52a8\u5185\u90e8\u9519\u8bef"); break;
        case 0x13: n = _T("\u8f93\u51fa\u4e0d\u652f\u6301 HDCP"); break;
        case 0x14: n = _T("\u8f93\u51fa\u4e0d\u652f\u6301 ACP"); break;
        case 0x16: n = _T("HDCP SRM \u4ece\u672a\u8bbe\u7f6e"); break;
        case 0x18: n = _T("HDCP \u786c\u4ef6\u5df2\u88ab\u5360\u7528"); break;
        case 0x1C: n = _T("\u8f93\u51fa\u6ca1\u6709 COPP \u8bed\u4e49"); break;
        case 0x1F: n = _T("\u8f93\u51fa\u6ca1\u6709 OPM \u8bed\u4e49"); break;
        case 0x20: n = _T("\u4e0d\u652f\u6301\u8be5\u4fe1\u4ee4"); break;
        default: break;
        }
        if (n) XSNPRINTF(buf, 160, _T("0x%08lX(%s)"), (unsigned long)hr, n);
        else XSNPRINTF(buf, 160, _T("0x%08lX"), (unsigned long)hr);
    } else if (fam == 0x80070000u) {
        /* HRESULT_FROM_WIN32：取系统文本，别再用 OPM 表硬套（同事 AMD 机器返回 0x8007001F 就被套错过） */
        TCHAR sysmsg[128];
        DWORD n = FormatMessageW(FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS,
                                 NULL, u & 0xFFFFu, 0, sysmsg, 128, NULL);
        while (n > 0 && (sysmsg[n - 1] == _T('\r') || sysmsg[n - 1] == _T('\n') ||
                         sysmsg[n - 1] == _T('.') || sysmsg[n - 1] == _T('\u3002') ||
                         sysmsg[n - 1] == _T(' '))) sysmsg[--n] = 0;
        if (n > 0) XSNPRINTF(buf, 160, _T("0x%08lX(%s)"), (unsigned long)hr, sysmsg);
        else XSNPRINTF(buf, 160, _T("0x%08lX(Win32 \u9519\u8bef %u)"), (unsigned long)hr, u & 0xFFFFu);
    } else {
        XSNPRINTF(buf, 160, _T("0x%08lX"), (unsigned long)hr);
    }
    return buf;
}
/* 官方 opmapi.h 里的第三个入口（MinGW 头文件未声明，运行时从 dxva2.dll 取）：
   按 adapter LUID + VidPnTarget 直接定位输出，虚拟显示 / 混合显卡 / 扩展坞路径下比 HMONITOR 可靠。 */
typedef HRESULT (WINAPI *PFN_OPMForTarget)(LUID *, ULONG, OPM_VIDEO_OUTPUT_SEMANTICS,
                                           IOPMVideoOutput **);

/* 取选中显示器的 adapter LUID 与 target id */
static BOOL qdc_luid_target(const char *dev, LUID *luid, ULONG *tid)
{
    WCHAR devW[32] = { 0 };
    const DWORD flagsArr[4] = { QDC_DATABASE_CURRENT, QDC_DATABASE_CURRENT | QDC_VIRTUAL_MODE_AWARE,
                                QDC_ONLY_ACTIVE_PATHS, QDC_ONLY_ACTIVE_PATHS | QDC_VIRTUAL_MODE_AWARE };
    int fi;
    if (dev) MultiByteToWideChar(CP_ACP, 0, dev, -1, devW, 32);
    for (fi = 0; fi < 4; fi++) {
        UINT32 np = 0, nm = 0, i;
        DISPLAYCONFIG_PATH_INFO *paths; DISPLAYCONFIG_MODE_INFO *modes;
        if (GetDisplayConfigBufferSizes(flagsArr[fi], &np, &nm) != 0) continue;
        paths = (DISPLAYCONFIG_PATH_INFO *)calloc(np, sizeof(*paths));
        modes = (DISPLAYCONFIG_MODE_INFO *)calloc(nm, sizeof(*modes));
        if (paths && modes && QueryDisplayConfig(flagsArr[fi], &np, paths, &nm, modes, NULL) == 0) {
            for (i = 0; i < np; i++) {
                DISPLAYCONFIG_PATH_INFO *p = &paths[i];
                DISPLAYCONFIG_SOURCE_DEVICE_NAME sn;
                if (!(p->flags & DISPLAYCONFIG_PATH_ACTIVE)) continue;
                ZeroMemory(&sn, sizeof(sn));
                sn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_SOURCE_NAME;
                sn.header.size = sizeof(sn);
                sn.header.adapterId = p->sourceInfo.adapterId;
                sn.header.id = p->sourceInfo.id;
                if (DisplayConfigGetDeviceInfo(&sn.header) != 0) continue;
                if (devW[0] && _wcsicmp(sn.viewGdiDeviceName, devW) != 0) continue;
                if (luid) *luid = p->sourceInfo.adapterId;
                if (tid) *tid = p->targetInfo.id;
                free(paths); free(modes);
                return TRUE;
            }
        }
        free(paths); free(modes);
    }
    return FALSE;
}

static void opm_query(EdidParsed *P, const char *dev)
{
    HMONITOR hm = NULL;
    ULONG n = 0, i;
    IOPMVideoOutput **outs = NULL;
    IOPMVideoOutput *vo = NULL;
    HRESULT hr = E_FAIL, hrT = 0, hrH = 0;
    RECT mr;

    P->opmValid = FALSE;
    P->opmHr = 0;
    P->opmHr2 = 0;
    P->opmMethod = 0;
    P->opmConnector = -1;
    P->opmProtMask = 0;
    P->opmHdcpLevel = -1;
    P->opmHwProt = -1;

    /* 方式一：按 LUID + targetId（官方 OPM 入口，动态取） */
    {
        LUID luid;
        ULONG tid = 0;
        HMODULE hDx;
        PFN_OPMForTarget pForTarget = NULL;
        if (qdc_luid_target(dev, &luid, &tid)) {
            hDx = GetModuleHandleW(L"dxva2.dll");
            if (!hDx) hDx = LoadLibraryW(L"dxva2.dll");
            if (hDx)
                pForTarget = (PFN_OPMForTarget)(void *)GetProcAddress(hDx, "OPMGetVideoOutputForTarget");
            if (pForTarget) {
                hr = pForTarget(&luid, tid, OPM_VOS_OPM_SEMANTICS, &vo);
                if (FAILED(hr) || !vo) hr = pForTarget(&luid, tid, OPM_VOS_COPP_SEMANTICS, &vo);
                if (SUCCEEDED(hr) && vo) {
                    P->opmMethod = 1;
                } else {
                    hrT = hr; vo = NULL;
                }
            }
        }
    }

    /* 方式二：按 HMONITOR（原来的路径） */
    if (!vo) {
        if (monitor_rect_for_dev(dev, &mr)) {
            POINT c;
            c.x = (mr.left + mr.right) / 2;
            c.y = (mr.top + mr.bottom) / 2;
            hm = MonitorFromPoint(c, MONITOR_DEFAULTTOPRIMARY);
        }
        if (!hm) {
            POINT c; c.x = 0; c.y = 0;
            hm = MonitorFromPoint(c, MONITOR_DEFAULTTOPRIMARY);
        }
        hr = OPMGetVideoOutputsFromHMONITOR(hm, OPM_VOS_COPP_SEMANTICS, &n, &outs);
        if (FAILED(hr) || n == 0 || !outs)
            hr = OPMGetVideoOutputsFromHMONITOR(hm, OPM_VOS_OPM_SEMANTICS, &n, &outs);
        if (SUCCEEDED(hr) && n > 0 && outs && outs[0]) {
            vo = outs[0];
            P->opmMethod = 2;
        } else {
            hrH = hr;
        }
    }

    if (!vo) {
        P->opmHr = (long)(hrT ? hrT : hrH);
        P->opmHr2 = (long)hrH;
        if (outs) CoTaskMemFree(outs);
        return;
    }
    {
        OPM_REQUESTED_INFORMATION ri;
        ULONG v;
        hr = opm_ask(vo, &G_OPM_GET_CONNECTOR_TYPE, NULL, 0, &ri);
        if (SUCCEEDED(hr) && ri.cbRequestedInformationSize >= 4)
            P->opmConnector = (int)*(ULONG *)ri.abRequestedInformation;
        hr = opm_ask(vo, &G_OPM_GET_SUPPORTED_PROTECTION_TYPES, NULL, 0, &ri);
        if (SUCCEEDED(hr) && ri.cbRequestedInformationSize >= 4 &&
            ri.cbRequestedInformationSize <= 8)
            P->opmProtMask = *(ULONG *)ri.abRequestedInformation;
        hr = opm_ask(vo, &G_OPM_GET_OUTPUT_HARDWARE_PROTECTION_SUPPORT, NULL, 0, &ri);
        if (SUCCEEDED(hr) && ri.cbRequestedInformationSize >= 4)
            P->opmHwProt = (int)*(ULONG *)ri.abRequestedInformation;
        v = OPMX_PROT_HDCP;
        hr = opm_ask(vo, &G_OPM_GET_ACTUAL_PROTECTION_LEVEL, &v, sizeof(v), &ri);
        if (SUCCEEDED(hr) && ri.cbRequestedInformationSize >= 4)
            P->opmHdcpLevel = (int)*(ULONG *)ri.abRequestedInformation;
        if (FAILED(hr)) { P->opmHr = (long)hr; }
        else P->opmValid = TRUE;
    }
    if (P->opmMethod == 1 && vo) vo->lpVtbl->Release(vo);
    else for (i = 0; i < n; i++) if (outs && outs[i]) outs[i]->lpVtbl->Release(outs[i]);
    if (outs) CoTaskMemFree(outs);
}

/* 查询 Windows 的 HDR / 高级色彩状态与 SDR 白点 */
static void advcolor_query(EdidParsed *P, const char *dev)
{
    WCHAR devW[32] = {0};
    DWORD flagsArr[2];
    int fi;

    P->acValid = FALSE;
    P->sdrWhiteValid = FALSE;
    if (dev) MultiByteToWideChar(CP_ACP, 0, dev, -1, devW, 32);
    flagsArr[0] = QDC_ONLY_ACTIVE_PATHS;
    flagsArr[1] = QDC_ONLY_ACTIVE_PATHS | QDC_VIRTUAL_MODE_AWARE;
    for (fi = 0; fi < 2; fi++) {
        UINT32 np = 0, nm = 0, i;
        DISPLAYCONFIG_PATH_INFO *paths;
        DISPLAYCONFIG_MODE_INFO *modes;
        if (GetDisplayConfigBufferSizes(flagsArr[fi], &np, &nm) != 0) continue;
        paths = (DISPLAYCONFIG_PATH_INFO *)calloc(np, sizeof(*paths));
        modes = (DISPLAYCONFIG_MODE_INFO *)calloc(nm, sizeof(*modes));
        if (paths && modes && QueryDisplayConfig(flagsArr[fi], &np, paths, &nm, modes, NULL) == 0) {
            for (i = 0; i < np; i++) {
                DISPLAYCONFIG_PATH_INFO *p = &paths[i];
                DISPLAYCONFIG_SOURCE_DEVICE_NAME sn;
                if (!(p->flags & DISPLAYCONFIG_PATH_ACTIVE)) continue;
                ZeroMemory(&sn, sizeof(sn));
                sn.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_SOURCE_NAME;
                sn.header.size = sizeof(sn);
                sn.header.adapterId = p->sourceInfo.adapterId;
                sn.header.id = p->sourceInfo.id;
                if (DisplayConfigGetDeviceInfo(&sn.header) != 0) continue;
                if (devW[0] && _wcsicmp(sn.viewGdiDeviceName, devW) != 0) continue;
                {
                    DISPLAYCONFIG_GET_ADVANCED_COLOR_INFO ci;
                    ZeroMemory(&ci, sizeof(ci));
                    ci.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_ADVANCED_COLOR_INFO;
                    ci.header.size = sizeof(ci);
                    ci.header.adapterId = p->targetInfo.adapterId;
                    ci.header.id = p->targetInfo.id;
                    if (DisplayConfigGetDeviceInfo(&ci.header) == 0) {
                        P->acValid = TRUE;
                        P->acSupported = ci.advancedColorSupported ? TRUE : FALSE;
                        P->acEnabled = ci.advancedColorEnabled ? TRUE : FALSE;
                        P->acWide = ci.wideColorEnforced ? TRUE : FALSE;
                        P->acBits = (int)ci.bitsPerColorChannel;
                        /* colorEncoding: 0=RGB 1=YCbCr444 2=YCbCr422 3=YCbCr420 4=未定义 */
                        P->acEnc = ((int)ci.colorEncoding <= 3) ? (int)ci.colorEncoding : 0;
                        P->acMode = -1;
                        /* 再用 INFO_2 的 activeColorMode 分清 SDR / ACM / HDR：
                           advancedColorEnabled=1 只代表“高级颜色开了”，
                           Win11 的自动颜色管理(ACM)也满足这个条件，但它不是 HDR。 */
                        {
                            ACI2_T a2;
                            ZeroMemory(&a2, sizeof(a2));
                            a2.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_ADVANCED_COLOR_INFO_2;
                            a2.header.size = sizeof(a2);
                            a2.header.adapterId = p->targetInfo.adapterId;
                            a2.header.id = p->targetInfo.id;
                            if (DisplayConfigGetDeviceInfo(&a2.header) == 0) {
                                P->acMode = (int)a2.activeColorMode;
                                P->acEnabled = (a2.activeColorMode == AC2_HDR) ? TRUE : FALSE;
                                if ((int)a2.bitsPerColorChannel > 0)
                                    P->acBits = (int)a2.bitsPerColorChannel;
                                if ((int)a2.colorEncoding <= 3)
                                    P->acEnc = (int)a2.colorEncoding;
                            }
                        }
                    }
                }
                {
                    DISPLAYCONFIG_SDR_WHITE_LEVEL sw;
                    ZeroMemory(&sw, sizeof(sw));
                    sw.header.type = DISPLAYCONFIG_DEVICE_INFO_GET_SDR_WHITE_LEVEL;
                    sw.header.size = sizeof(sw);
                    sw.header.adapterId = p->targetInfo.adapterId;
                    sw.header.id = p->targetInfo.id;
                    if (DisplayConfigGetDeviceInfo(&sw.header) == 0 && sw.SDRWhiteLevel) {
                        P->sdrWhiteValid = TRUE;
                        P->sdrWhite = (int)sw.SDRWhiteLevel;
                    }
                }
                free(paths); free(modes);
                return;
            }
        }
        free(paths); free(modes);
    }
}

/* ==================================================================== */
/*  --diag-edid：把 EDID 读取决策写入 edid_diag.txt                       */
/*  用于排查“读到的显示器型号与实际不符”（多为历史显示器 EDID 残留）。    */
/* ==================================================================== */
static void edid_diag_dump(HWND hwnd)
{
    static TCHAR buf[24576];
    SB sb;
    TCHAR path[MAX_PATH];
    int t, i;
    WORD gMfg = 0, gProd = 0;
    TCHAR gName[80];
    SYSTEMTIME st;

    if (g_tmonN == 0) enumerate_target_monitors();
    sb_init(&sb, buf, sizeof(buf) / sizeof(TCHAR));
    sb_addf(&sb, _T("Auto Timing 32 \u00b7 EDID \u8bfb\u53d6\u8bca\u65ad\n"));
    GetLocalTime(&st);
    sb_addf(&sb, _T("\u751f\u6210\u65f6\u95f4: %04d-%02d-%02d %02d:%02d:%02d\n\n"),
            st.wYear, st.wMonth, st.wDay, st.wHour, st.wMinute, st.wSecond);

    sb_addf(&sb, _T("==== \u663e\u793a\u5668\u679a\u4e3e\uff08\u672c\u673a\uff09 ====\n"));
    for (t = 0; t < g_tmonN; t++) {
        TargetMon *m = &g_tmon[t];
        WCHAR mp[256], fr[128];
        WORD mf = 0, pr = 0;
        char mpA[400];
        mpA[0] = 0;
        fr[0] = 0;
        qdc_target(m->devName, mp, 256, fr, 128, &mf, &pr);
        if (mp[0]) WideCharToMultiByte(CP_ACP, 0, mp, -1, mpA, sizeof(mpA), NULL, NULL);
        sb_addf(&sb, _T("  %d) %hs%s\n"), t + 1, m->devName, m->primary ? _T(" [\u4e3b\u5c4f]") : _T(""));
        sb_addf(&sb, _T("     \u7c7b\u5f0f ID  : %hs\n"), m->monId);
        sb_addf(&sb, _T("     \u89e3\u6790\u5b9e\u4f8b: %hs\n"),
                m->instId[0] ? m->instId : "\uff08\u672a\u89e3\u6790\u51fa\uff09");
        sb_addf(&sb, _T("     \u94fe\u8def\u6807\u8bc6: 0x%04X / 0x%04X   \u94fe\u8def\u540d\u79f0: %s\n"),
                mf, pr, fr[0] ? fr : _T("?"));
        sb_addf(&sb, _T("     \u8bbe\u5907\u8def\u5f84: %hs\n"), mpA[0] ? mpA : "\uff08\u672a\u53d6\u5230\uff09");
    }

    sb_addf(&sb, _T("\n==== \u5019\u9009 EDID\uff08\u9009\u4e2d\uff1a%hs\uff09 ====\n"),
            (g_tmonSel >= 0 && g_tmonSel < g_tmonN) ? g_tmon[g_tmonSel].devName : "?");
    if (g_tmonN > 0) {
        const char *want = g_tmon[g_tmonSel].instId[0] ? g_tmon[g_tmonSel].instId
                                                       : g_tmon[g_tmonSel].monId;
        static MonInfo mons[16];
        int nmon = 0, afterDirect, afterSetup, afterWmi, best = -1, bestScore = -1;
        BYTE dummy[1024]; DWORD dlen = 0; char dnm[256];
        TCHAR linked[80];
        dnm[0] = 0; linked[0] = 0;
        if (!g_edidFile[0]) edid_gpu_ids(&gMfg, &gProd, linked, 80);
        _tcscpy(gName, linked);

        memset(mons, 0, sizeof(mons));
        if (direct_monitor_edid(want, dummy, sizeof(dummy), &dlen, dnm)) {
            memset(&mons[nmon], 0, sizeof(MonInfo));
            memcpy(mons[nmon].edid, dummy, dlen); mons[nmon].edidLen = dlen;
            strncpy(mons[nmon].instId, want, sizeof(mons[nmon].instId) - 1);
            strncpy(mons[nmon].name, dnm, sizeof(mons[nmon].name) - 1);
            mons[nmon].valid = TRUE; nmon++;
        }
        afterDirect = nmon;
        setupapi_present_edid(mons, &nmon);
        afterSetup = nmon;
        wmi_read_edid(mons, &nmon);
        afterWmi = nmon;
        scan_registry_edid(mons, &nmon);

        for (i = 0; i < nmon; i++) {
            TCHAR ch[24];
            DWORD em = 0, ep = 0;
            int sc;
            _tcscpy(ch, (i < afterDirect) ? _T("\u6ce8\u518c\u8868\u76f4\u8bfb")
                     : (i < afterSetup) ? _T("SetupAPI")
                     : (i < afterWmi)   ? _T("WMI")
                                        : _T("\u6ce8\u518c\u8868\u5168\u626b\u63cf"));
            sc = cand_score(mons[i].edid, mons[i].edidLen, mons[i].instId, mons[i].name,
                            want, gMfg, gProd, gName);
            if (mons[i].edidLen >= 128) {
                em = ((DWORD)mons[i].edid[8] << 8) | mons[i].edid[9];
                ep = ((DWORD)mons[i].edid[11] << 8) | mons[i].edid[10];
            }
            sb_addf(&sb, _T("  %-12s %-44hs %4lu \u5b57\u8282  \u5382\u5546=0x%04X \u4ea7\u54c1=0x%04X  ")
                         _T("\u5b9e\u4f8b%s \u6807\u8bc6%s \u540d\u79f0%s  \u5f97\u5206=%d\n"),
                    ch, mons[i].instId[0] ? mons[i].instId : "?", (unsigned long)mons[i].edidLen,
                    em, ep,
                    inst_match(mons[i].instId, want) ? _T("\u2713") : _T("\u2717"),
                    (gMfg && edid_id_match(em, ep, gMfg, gProd)) ? _T("\u2713") : _T("\u2717"),
                    name_contains(mons[i].name, gName) ? _T("\u2713") : _T("\u2717"),
                    sc);
            if (sc > bestScore) { bestScore = sc; best = i; }
        }
        if (best >= 0)
            sb_addf(&sb, _T("\n[\u7ed3\u8bba] \u91c7\u7528\u7b2c %d \u4e2a\u5019\u9009\uff0c\u5f97\u5206 %d\uff1b")
                         _T("\u94fe\u8def\u6807\u8bc6 0x%04X/0x%04X\uff0c\u94fe\u8def\u540d\u79f0 %s\n"),
                    best + 1, bestScore, gMfg, gProd, gName[0] ? gName : _T("?"));
        else
            sb_addf(&sb, _T("\n[\u7ed3\u8bba] \u6ca1\u6709\u4efb\u4f55\u5019\u9009 EDID\n"));
    }

    sb_addf(&sb, _T("\n==== \u5408\u6210\u7528\u4f8b\uff1a\u6a21\u62df\u201c\u6362\u8fc7\u663e\u793a\u5668\u3001\u65e7 EDID \u66f4\u957f\u201d ====\n"));
    {
        static BYTE oldE[384], curE[128];
        int scOld, scCur;
        memset(oldE, 0, sizeof(oldE)); memset(curE, 0, sizeof(curE));
        oldE[8] = 0x05; oldE[9] = 0xD4; oldE[10] = 0x5A; oldE[11] = 0x25;   /* ANT 0x255A */
        curE[8] = 0x21; curE[9] = 0x63; curE[10] = 0x70; curE[11] = 0x32;   /* HKC 0x3270 */
        scOld = cand_score(oldE, 384, "DISPLAY\\DELD0E6\\1&15ecd195&3&UID256", "Dell S2719DGF",
                           "DISPLAY\\HKC3270\\5&2824990e&0&UID4355", 0x6321, 0x3270, _T("GS32UK"));
        scCur = cand_score(curE, 128, "DISPLAY\\HKC3270\\1&8713bca&0&UID0", "Generic Monitor (GS32UK)",
                           "DISPLAY\\HKC3270\\5&2824990e&0&UID4355", 0x6321, 0x3270, _T("GS32UK"));
        sb_addf(&sb, _T("  \u65e7\u663e\u793a\u5668 EDID\uff08384 \u5b57\u8282\uff0c\u4e0d\u5339\u914d\uff09\u5f97\u5206 = %d\n"), scOld);
        sb_addf(&sb, _T("  \u5f53\u524d\u663e\u793a\u5668 EDID\uff08128 \u5b57\u8282\uff0c\u6807\u8bc6\u4e0e\u540d\u79f0\u5747\u5339\u914d\uff09\u5f97\u5206 = %d\n"), scCur);
        sb_addf(&sb, _T("  => \u91c7\u7528\u5f53\u524d\u663e\u793a\u5668\uff1a%s\uff08\u65e7\u7248\u201c\u53d6\u6700\u957f\u201d\u4f1a\u8bef\u7528\u65e7 EDID\uff09\n"),
                (scCur > scOld) ? _T("\u662f \u2713") : _T("\u5426 \u2717"));
    }

    XSNPRINTF(path, MAX_PATH, _T("%s"), _T("edid_diag.txt"));
    if (GetModuleFileName(NULL, path, MAX_PATH)) {
        TCHAR *slash = _tcsrchr(path, _T('\\'));
        if (slash) _tcscpy(slash + 1, _T("edid_diag.txt"));
    }
    {
        HANDLE hf = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                               FILE_ATTRIBUTE_NORMAL, NULL);
        if (hf != INVALID_HANDLE_VALUE) {
            int u8n = WideCharToMultiByte(CP_UTF8, 0, buf, -1, NULL, 0, NULL, NULL);
            char *u8 = (u8n > 0) ? (char *)malloc((size_t)u8n + 1) : NULL;
            DWORD wr = 0;
            if (u8) {
                const unsigned char bom[3] = { 0xEF, 0xBB, 0xBF };
                WideCharToMultiByte(CP_UTF8, 0, buf, -1, u8, u8n, NULL, NULL);
                WriteFile(hf, bom, 3, &wr, NULL);
                WriteFile(hf, u8, (DWORD)(u8n - 1), &wr, NULL);
                free(u8);
            }
            CloseHandle(hf);
        }
    }
    {
        TCHAR msg[700];
        XSNPRINTF(msg, sizeof(msg) / sizeof(TCHAR),
                  _T("EDID \u8bfb\u53d6\u8bca\u65ad\u5df2\u5199\u5165\uff1a\n\n%s\n\n")
                  _T("\u5185\u5bb9:\u663e\u793a\u5668\u89e3\u6790\u51fa\u7684\u679a\u4e3e\u5b9e\u4f8b\u3001\u94fe\u8def\u6807\u8bc6\u4e0e\u540d\u79f0\u3001")
                  _T("\u6bcf\u4e2a\u5019\u9009 EDID \u7684\u5f97\u5206\u4e0e\u6700\u7ec8\u91c7\u7528\u3002"),
                  path);
        MessageBox(hwnd, msg, _T("EDID \u8bfb\u53d6\u8bca\u65ad"), MB_OK | MB_ICONINFORMATION);
    }
}

/* ==================================================================== */
/*  报告生成                                                             */
/* ==================================================================== */
static void top_timings_text(SB *sb, EdidParsed *P)
{
    int order[96], n = 0, i, j, k;
    for (i = 0; i < P->dtdN && i < 96; i++) {
        j = n++;
        while (j > 0 && P->dtd[order[j - 1]].pclkHz < P->dtd[i].pclkHz) {
            order[j] = order[j - 1];
            j--;
        }
        order[j] = i;
    }
    if (!n) { sb_addf(sb, _T("  （无 DTD）\r\n")); return; }
    for (k = 0; k < 3 && k < n; k++) {
        DtdT *t = &P->dtd[order[k]];
        sb_addf(sb, _T("  %d) %-26s 像素时钟 %8.2f MHz   行频 %7.1f kHz\r\n"),
                k + 1, t->name, t->pclkHz / 1000.0, t->hkhz);
    }
}

static void edid_check(void)
{
    const BYTE *e = g_rawEdid;
    DWORD len = g_rawLen;
    SB sb;
    int i;
    SYSTEMTIME st;
    WORD gmfg = 0, gprod = 0;
    TCHAR gname[80] = _T("");
    BOOL gpuOk;

    g_findN = 0;
    g_findQuiet = 0;
    memset(&g_ep, 0, sizeof(g_ep));
    sb_init(&sb, g_report, sizeof(g_report) / sizeof(TCHAR));

    if (len < 128) {
        sb_addf(&sb, _T("【没有可校验的 EDID 数据】\r\n\r\n"));
        sb_addf(&sb, _T("请先点“重新读取 EDID(&R)”。若仍读不到，可尝试以管理员身份运行，\r\n"));
        sb_addf(&sb, _T("或在“显示器”下拉框里换一台再试。\r\n\r\n"));
        sb_addf(&sb, _T("诊断信息: %s\r\n"), g_edidDiag[0] ? g_edidDiag : _T("(无)"));
        g_reportLen = (int)sb.len;
        return;
    }

    edid_parse_all(e, len, &g_ep);
    /* 文件模式下不做 GPU 标识核对（文件未必属于当前显示器） */
    gpuOk = g_edidFile[0] ? FALSE : edid_gpu_ids(&gmfg, &gprod, gname, 80);
    /* Windows 侧状态（HDR 高级色彩 / HDCP）：文件模式下不做，避免与文件张冠李戴 */
    if (!g_edidFile[0]) {
        advcolor_query(&g_ep, sel_dev());
        opm_query(&g_ep, sel_dev());
        link_measured();          /* 厂商 SDK 实测链路：先测一次，规则(045)与报告共用 */
        nvapi_gpu_hdcp(sel_dev_t(), &g_ep);   /* NVIDIA GPU 侧 HDCP 密钥/熔丝状态 */
    }
    g_ep.gpuValid = gpuOk;
    g_ep.gpuMfg = gmfg;
    g_ep.gpuProd = gprod;
    XSNPRINTF(g_ep.gpuName, 80, _T("%s"), gname);
    GetLocalTime(&st);
    edid_run_rules(e, len);

    /* ---------- 表头 ---------- */
    sb_addf(&sb, _T("======================================================================\r\n"));
    sb_addf(&sb, _T("Auto Timing 32 · EDID 校验报告\r\n"));
    sb_addf(&sb, _T("======================================================================\r\n"));
    sb_addf(&sb, _T("显示器   : %s%s%s\r\n"),
            g_ep.name[0] ? g_ep.name : (g_monitorName[0] ? g_monitorName : _T("(未知)")),
            g_ep.descName ? _T("") : _T("（无 0xFC 名称描述符）"),
            (!g_edidFile[0] && g_edidSuspect)
                ? _T("   ⚠ 与链路上报不一致，很可能不是所选显示器的 EDID（见下方 EDID-052/053）")
                : _T(""));
    sb_addf(&sb, _T("接口     : %hs\r\n"), sel_dev() ? sel_dev() : "?");
    if (g_edidFile[0])
        sb_addf(&sb, _T("来源     : 文件 %s（%lu 字节）\r\n"), g_edidFile, (unsigned long)len);
    else if (g_srcChosen[0])
        sb_addf(&sb, _T("来源     : %s\r\n"), g_srcChosen);
    else
        sb_addf(&sb, _T("来源     : 系统注册表 / WMI\r\n"));
    sb_addf(&sb, _T("数据量   : %lu 字节 = %d 个完整 128 字节块（基本块声明扩展块 %d 个）\r\n"),
            (unsigned long)len, g_ep.blocks, g_ep.extCount);
    if (gpuOk)
        sb_addf(&sb, _T("GPU 标识 : %04X / 0x%04X%s\r\n"), g_ep.gpuMfg, g_ep.gpuProd,
                (gpu_mfg_match(g_ep.gpuMfg, g_ep.mfgRaw) && g_ep.gpuProd == g_ep.prod)
                    ? _T("   \u2714 与解析结果一致") : _T("   \u2718 与解析结果不一致"));
    else if (g_edidFile[0])
        sb_addf(&sb, _T("GPU 标识 : 文件模式，不做主机侧标识核对\r\n"));
    else
        sb_addf(&sb, _T("GPU 标识 : 未取到（无法用主机侧标识核对是否读错显示器）\r\n"));
    if (g_rules.loaded)
        sb_addf(&sb, _T("规则文件 : %s（已启用公司规则 039/040/041/043/046/047/048/049/050/070/071/078/079/080/081/082）\r\n"),
                g_rules.path[0] ? g_rules.path : _T("rules.json"));
    sb_addf(&sb, _T("生成时间 : %04d-%02d-%02d %02d:%02d:%02d\r\n"),
            st.wYear, st.wMonth, st.wDay, st.wHour, st.wMinute, st.wSecond);
    /* Windows 侧状态（不来自 EDID） */
    {
        TCHAR ac[260], hd[520];
        if (g_ep.acValid)
            XSNPRINTF(ac, sizeof(ac) / sizeof(TCHAR),
                _T("HDR/高级色彩 %s · %d bit/通道 · 链路 %s%s"),
                (g_ep.acMode == AC2_HDR) ? _T("HDR 已开启")
                : (g_ep.acMode == AC2_WCG) ? _T("ACM(自动颜色管理) 已开启，非 HDR")
                : g_ep.acEnabled ? _T("\u5df2\u5f00\u542f")
                               : (g_ep.acSupported ? _T("\u672a\u5f00\u542f\uff08\u652f\u6301\uff09")
                                                   : _T("\u4e0d\u652f\u6301")),
                g_ep.acBits,
                (g_ep.acEnc == 1) ? _T("YCbCr444") : (g_ep.acEnc == 2) ? _T("YCbCr422")
                                  : (g_ep.acEnc == 3) ? _T("YCbCr420") : _T("RGB"),
                g_ep.acWide ? _T(" · 强制宽色域") : _T(""));
        else
            _tcscpy(ac, _T("\u672a\u53d6\u5230\uff08DISPLAYCONFIG \u67e5\u8be2\u5931\u8d25\uff09"));
        if (g_ep.sdrWhiteValid) {
            TCHAR t[64];
            XSNPRINTF(t, 64, _T(" \u00b7 SDR \u767d\u70b9\u539f\u59cb\u503c %d"), g_ep.sdrWhite);
            _tcscat(ac, t);
        }
        sb_addf(&sb, _T("\u7cfb\u7edf\u72b6\u6001 : %s\r\n"), ac);

        if (g_ep.opmValid) {
            unsigned m = g_ep.opmProtMask;
            XSNPRINTF(hd, sizeof(hd) / sizeof(TCHAR),
                _T("OPM:%s \u00b7 \u8fde\u63a5\u5668 %s \u00b7 \u652f\u6301\u7684\u4fdd\u62a4\u7c7b\u578b%s%s%s \u00b7 ")
                _T("HDCP \u5f53\u524d %s \u00b7 \u786c\u4ef6\u4fdd\u62a4 %s"),
                (g_ep.opmMethod == 1) ? _T("\u76ee\u6807\u8def\u5f84(LUID+target)") : _T("HMONITOR"),
                opm_conn_name(g_ep.opmConnector),
                (m & OPMX_PROT_HDCP) ? _T(" HDCP") : _T(""),
                (m & OPMX_PROT_COPP_HDCP) ? _T(" COPP\u517c\u5bb9HDCP") : _T(""),
                (m & OPMX_PROT_DPCP) ? _T(" DPCP") : _T(""),
                (g_ep.opmHdcpLevel == 1) ? _T("\u5df2\u542f\u7528")
                                         : (g_ep.opmHdcpLevel == 0 ? _T("\u672a\u542f\u7528") : _T("\u672a\u77e5")),
                (g_ep.opmHwProt == 1) ? _T("\u652f\u6301")
                                      : (g_ep.opmHwProt == 0 ? _T("\u4e0d\u652f\u6301") : _T("\u672a\u77e5")));
        } else {
            XSNPRINTF(hd, sizeof(hd) / sizeof(TCHAR),
                _T("\u672a\u53d6\u5f97\uff08OPM \u4e24\u6761\u8def\u5f84\u90fd\u5931\u8d25\uff1a\u76ee\u6807 %s / HMONITOR %s\uff09\u00b7 "),
                opm_status_name(g_ep.opmHr), opm_status_name(g_ep.opmHr2));
            _tcscat(hd, _T("EDID \u4e0d\u643a\u5e26 HDCP\uff1aDisplayPort \u7531 DPCD\u3001HDMI \u7531\u94fe\u8def\u8ba4\u8bc1\u51b3\u5b9a\r\n"));
            _tcscat(hd, _T("           "));
            { TCHAR ad[220]; adapters_text(ad, 220); _tcscat(hd, ad); }
        }
        sb_addf(&sb, _T("HDCP     : %s\r\n"), hd);
        if (g_amdLink.hdcpOk) {
            sb_addf(&sb, _T("HDCP(AMD) : AMD ADLX ｜ 显示器支持 HDCP：%s ｜ 当前已启用：%s\r\n"),
                    g_amdLink.hdcpSupported ? _T("是") : _T("否"),
                    g_amdLink.hdcpEnabled ? _T("是") : _T("否"));
        }
        if (g_ep.nvHdcpOk) {
            TCHAR t[200];
            nv_hdcp_text(g_ep.nvHdcpFuse, g_ep.nvHdcpKeySrc, g_ep.nvHdcpKeyState, t, 200);
            sb_addf(&sb, _T("GPU HDCP : NVIDIA GPU \u4fa7 %s\r\n"), t);
            if (g_ep.nvHdcpKeyState == 1)
                sb_addf(&sb, _T("           \u6ce8\uff1aNVAPI \u5b57\u6bb5\u4e0a\u62a5\u201c\u5bc6\u94a5\u72b6\u6001=\u7f3a\u5931\u201d\uff08\u540c\u65f6\u7194\u4e1d=\u5df2\u542f\u7528\u3001\u6765\u6e90=\u7194\u4e1d\uff09\uff0c")
                         _T("\u542b\u4e49\u4ee5 NVIDIA \u5b98\u65b9\u5de5\u5177\u4e3a\u51c6\uff1b\u82e5\u5c5e\u5b9e\uff0c\u5219 GPU \u4fa7\u65e0\u6cd5\u5efa\u7acb HDCP\r\n"));
            else if (g_ep.nvHdcpKeyState == 2 && g_ep.nvHdcpFuse == 2)
                sb_addf(&sb, _T("           GPU \u4fa7\u5177\u5907 HDCP \u80fd\u529b\uff08\u94fe\u8def\u5f53\u524d\u662f\u5426\u52a0\u5bc6\u4ecd\u9700 OPM/DPCD \u5224\u5b9a\uff09\r\n"));
        }
    }

    /* ---------- 结论 ---------- */
    {
        const TCHAR *verdict = g_ep.nErr ? _T("不合格")
                            : (g_ep.nWarn ? _T("有条件通过") : _T("通过"));
        sb_addf(&sb, _T("\r\n结论: %s    错误 %d / 警告 %d / 提示 %d\r\n"),
                verdict, g_ep.nErr, g_ep.nWarn, g_ep.nInfo);
        if (g_findN == 0) {
            sb_addf(&sb, _T("  \u2714 所有已实现规则全部通过。\r\n"));
        } else {
            int sev, k;
            sb_addf(&sb, _T("----------------------------------------------------------------------\r\n"));
            for (sev = SEV_ERR; sev >= SEV_INFO; sev--) {
                for (k = 0; k < g_findN; k++) {
                    Finding *f = &g_find[k];
                    if (f->sev != sev) continue;
                    sb_addf(&sb, _T("  %s [%s] %s\r\n"), sev_mark(f->sev), f->code, f->msg);
                    if (f->where[0]) sb_addf(&sb, _T("        位置: %s\r\n"), f->where);
                    if (f->hint[0])  sb_addf(&sb, _T("        建议: %s\r\n"), f->hint);
                }
            }
            sb_addf(&sb, _T("----------------------------------------------------------------------\r\n"));
            for (k = 0; k < g_findN; k++)
                if (_tcsicmp(g_find[k].code, _T("EDID-022")) == 0) {
                    sb_addf(&sb, _T("重点：EDID-022 命中——高刷显示器最常见的实机故障原因，优先修掉。\r\n"));
                    break;
                }
        }
    }

    /* ---------- 一、字段解析 ---------- */
    sb_addf(&sb, _T("\r\n【一、字段解析】\r\n"));
    sb_addf(&sb, _T("  厂商代码    : %-4s          产品代码: 0x%04X\r\n"), g_ep.mfg, g_ep.prod);
    sb_addf(&sb, _T("  序列号      : %lu（数值）"), (unsigned long)g_ep.serial);
    if (g_ep.serialStr[0]) sb_addf(&sb, _T("   字符串: %s"), g_ep.serialStr);
    sb_addf(&sb, _T("\r\n"));
    sb_addf(&sb, _T("  生产日期    : %d 年第 %d 周\r\n"), g_ep.year, g_ep.week);
    sb_addf(&sb, _T("  EDID 版本   : %d.%d            扩展块: 声明 %d / 实到 %d\r\n"),
            g_ep.version, g_ep.revision, g_ep.extCount, g_ep.blocks - 1);
    if (g_ep.digital)
        sb_addf(&sb, _T("  视频输入    : 数字 / %s / %s / %s\r\n"),
                iface_name(g_ep.ifCode), depth_name(g_ep.depthCode),
                colortype_name(g_ep.colorType));
    else
        sb_addf(&sb, _T("  视频输入    : 模拟（VGA）\r\n"));
    if (g_ep.diagInch > 0)
        sb_addf(&sb, _T("  屏幕尺寸    : %d x %d cm（对角 %.1f 英寸）\r\n"),
                g_ep.sizeH, g_ep.sizeV, g_ep.diagInch);
    else if (g_ep.aspectMode)
        sb_addf(&sb, _T("  屏幕尺寸    : 未声明，%s宽高比 %.2f:1\r\n"),
                g_ep.aspectMode == 1 ? _T("横向") : _T("纵向"), g_ep.aspect);
    else
        sb_addf(&sb, _T("  屏幕尺寸    : 未声明\r\n"));
    if (g_ep.gamma100 == 0xFF)
        sb_addf(&sb, _T("  Gamma       : 未声明（按 2.20 处理）   sRGB: %s\r\n"),
                g_ep.srgb ? _T("是") : _T("否"));
    else
        sb_addf(&sb, _T("  Gamma       : %.2f                 sRGB: %s\r\n"),
                (g_ep.gamma100 + 100) / 100.0, g_ep.srgb ? _T("是") : _T("否"));
    sb_addf(&sb, _T("  特性        : %s%s%s首选时序: %s   连续频率: %s\r\n"),
            g_ep.standby ? _T("待机 ") : _T(""), g_ep.suspend ? _T("挂起 ") : _T(""),
            g_ep.activeOff ? _T("关机 ") : _T(""),
            g_ep.prefTiming ? _T("是") : _T("否"), g_ep.contFreq ? _T("是") : _T("否"));
    if (g_ep.rangeOk)
        sb_addf(&sb, _T("  刷新率范围  : %d - %d Hz   行频 %d - %d kHz   最大像素时钟 %d MHz（%s）\r\n"),
                g_ep.vmin, g_ep.vmax, g_ep.hmin, g_ep.hmax, g_ep.maxpclk,
                rangelimit_flags_name(g_ep.rangeFlags));
    else
        sb_addf(&sb, _T("  刷新率范围  : 未声明（缺 0xFD 范围限制描述符）\r\n"));
    sb_addf(&sb, _T("  时序数量    : 已建立 %d / 标准 %d / 详细 DTD %d（含扩展块）\r\n"),
            g_ep.estN, g_ep.stdN, g_ep.dtdN);
    {
        TCHAR cap[400];
        cap[0] = 0;
        if (g_ep.hasCta) {
            TCHAR t[80];
            XSNPRINTF(t, 80, _T("CTA-861 rev%d（VIC %d 个）"), g_ep.ctaRev, g_ep.svdN);
            _tcscat(cap, t);
        }
        if (g_ep.hasDid) {
            TCHAR t[64];
            XSNPRINTF(t, 64, _T("%sDisplayID %X.%X"), cap[0] ? _T("; ") : _T(""),
                      g_ep.didVer >> 4, g_ep.didVer & 0x0F);
            _tcscat(cap, t);
        }
        if (g_ep.hasFreeSync) _tcscat(cap, cap[0] ? _T("; AMD FreeSync") : _T("AMD FreeSync"));
        if (g_ep.hasHdmiF) _tcscat(cap, cap[0] ? _T("; HDMI Forum VSDB") : _T("HDMI Forum VSDB"));
        else if (g_ep.hasHdmi14) _tcscat(cap, cap[0] ? _T("; HDMI 1.4 VSDB") : _T("HDMI 1.4 VSDB"));
        if (g_ep.hasHdr) _tcscat(cap, cap[0] ? _T("; HDR 静态元数据") : _T("HDR 静态元数据"));
        if (g_ep.hasDsc) _tcscat(cap, cap[0] ? _T("; DSC") : _T("DSC"));
        if (g_ep.vrrMax) {
            TCHAR t[64];
            XSNPRINTF(t, 64, _T("%sVRR %d-%d Hz"), cap[0] ? _T("; ") : _T(""),
                      g_ep.vrrEffMax > 0 ? g_ep.vrrEffMin : g_ep.vrrMin,
                      g_ep.vrrEffMax > 0 ? g_ep.vrrEffMax : g_ep.vrrMax);
            _tcscat(cap, t);
        }
        sb_addf(&sb, _T("  扩展能力    : %s\r\n"), cap[0] ? cap : _T("（未解析到扩展能力块）"));
    }
    if (g_ep.gamutArea > 0.0) {
        sb_addf(&sb, _T("  色域坐标    : R(%.4f,%.4f) G(%.4f,%.4f) B(%.4f,%.4f) W(%.4f,%.4f)\r\n"),
                g_ep.rx, g_ep.ry, g_ep.gx, g_ep.gy, g_ep.bx, g_ep.by, g_ep.wx, g_ep.wy);
        sb_addf(&sb, _T("  色域容积    : %.4f（sRGB %d%% / DCI-P3 %d%% / AdobeRGB %d%% / BT.2020 %d%%）\r\n"),
                g_ep.gamutArea,
                (int)(g_ep.gamutVol[0] * 100 + 0.5), (int)(g_ep.gamutVol[1] * 100 + 0.5),
                (int)(g_ep.gamutVol[2] * 100 + 0.5), (int)(g_ep.gamutVol[3] * 100 + 0.5));
        sb_addf(&sb, _T("  色域覆盖率  : sRGB %d%% / DCI-P3 %d%% / AdobeRGB %d%% / BT.2020 %d%%")
                     _T("（\u4e0e\u76ee\u6807\u8272\u7a7a\u95f4\u4e09\u89d2\u5f62\u6c42\u4ea4\u9762\u79ef\u6bd4\uff09\r\n"),
                (int)(g_ep.gamutCov[0] * 100 + 0.5), (int)(g_ep.gamutCov[1] * 100 + 0.5),
                (int)(g_ep.gamutCov[2] * 100 + 0.5), (int)(g_ep.gamutCov[3] * 100 + 0.5));
        sb_addf(&sb, _T("                （\u6309 EDID \u58f0\u660e\u7684\u8272\u5ea6\u5750\u6807\u8ba1\u7b97\uff0c10 \u4f4d\u91cf\u5316\u7cbe\u5ea6\uff1b")
                     _T("\u9762\u677f\u5b9e\u6d4b\u8272\u57df\u9700\u8272\u5ea6\u8ba1\uff09\r\n"));
    }
    if (g_ep.ppi > 0)
        sb_addf(&sb, _T("  像素密度    : %d PPI\r\n"), g_ep.ppi);
    if (g_ep.vrrEffMax > 0) {
        sb_addf(&sb, _T("  VRR \u533a\u95f4    : %d - %d Hz\uff08\u5408\u5e76\u5404\u6765\u6e90\u53d6\u6700\u5bbd\u503c\uff09\r\n"),
                g_ep.vrrEffMin, g_ep.vrrEffMax);
        {
            TCHAR srcs[260];
            srcs[0] = 0;
            if (g_ep.rangeOk) {
                TCHAR t[64];
                XSNPRINTF(t, 64, _T("%s0xFD %d-%d"), srcs[0] ? _T(" \u00b7 ") : _T(""),
                          g_ep.vmin, g_ep.vmax);
                _tcscat(srcs, t);
            }
            if (g_ep.fsVMax) {
                TCHAR t[64];
                XSNPRINTF(t, 64, _T("%sAMD 8 \u4f4d %d-%d"), srcs[0] ? _T(" \u00b7 ") : _T(""),
                          g_ep.fsVMin, g_ep.fsVMax);
                _tcscat(srcs, t);
            }
            if (g_ep.vrrMax && g_ep.hasHdmiF) {
                TCHAR t[80];
                XSNPRINTF(t, 80, _T("%sHDMI Forum %d-%d"), srcs[0] ? _T(" \u00b7 ") : _T(""),
                          g_ep.vrrMin, g_ep.vrrMax);
                _tcscat(srcs, t);
            }
            if (g_ep.topHz >= 20.0) {
                TCHAR t[80];
                XSNPRINTF(t, 80, _T("%s\u6700\u9ad8\u5df2\u58f0\u660e\u65f6\u5e8f %.0f"),
                          srcs[0] ? _T(" \u00b7 ") : _T(""), g_ep.topHz);
                _tcscat(srcs, t);
            }
            if (g_ep.hasAmdTail) {
                TCHAR t[120];
                XSNPRINTF(t, 120, _T("%sAMD \u79c1\u6709\u533a \u5b57\u828213=%d / 16\u4f4d\u5c0f\u7aef=%d"),
                          srcs[0] ? _T(" \u00b7 ") : _T(""), g_ep.amdTailByte, g_ep.amdTailLe16);
                _tcscat(srcs, t);
            }
            sb_addf(&sb, _T("                \u6765\u6e90: %s\r\n"),
                    srcs[0] ? srcs : _T("\uff08\u672a\u8bfb\u5230 VRR \u58f0\u660e\uff09"));
        }
    } else if (g_ep.vrrMax)
        sb_addf(&sb, _T("  VRR \u533a\u95f4    : %d - %d Hz\r\n"), g_ep.vrrMin, g_ep.vrrMax);

    if (g_ep.hasHdr) {
        TCHAR e[140];
        e[0] = 0;
        if (g_ep.hdrEotf & 1) _tcscat(e, _T("\u4f20\u7edfSDR "));
        if (g_ep.hdrEotf & 2) _tcscat(e, _T("\u4f20\u7edfHDR(PQ) "));
        if (g_ep.hdrEotf & 4) _tcscat(e, _T("PQ(ST2084) "));
        if (g_ep.hdrEotf & 8) _tcscat(e, _T("HLG"));
        {   /* 去掉末尾多余空格，避免后面接 “·” 时出现双空格 */
            size_t _L = _tcslen(e);
            while (_L > 0 && e[_L - 1] == _T(' ')) e[--_L] = 0;
        }
        sb_addf(&sb, _T("  HDR \u58f0\u660e    : %s"), e[0] ? e : _T("\uff08EOTF \u4f4d\u4e3a 0\uff09"));
        if (g_ep.hdrStaticMeta) sb_addf(&sb, _T(" \u00b7 \u9759\u6001\u5143\u6570\u636e \u7c7b\u578b1"));
        if (g_ep.hdrMaxLum > 0.0)
            sb_addf(&sb, _T(" \u00b7 \u671f\u671b\u6700\u5927\u4eae\u5ea6 %.0f nits / \u6700\u5c0f %.2f nits"),
                    g_ep.hdrMaxLum, g_ep.hdrMinLum);
        if (g_ep.hdrMaxFALL > 0.0) sb_addf(&sb, _T(" / \u5e27\u5747 %.0f nits"), g_ep.hdrMaxFALL);
        sb_addf(&sb, _T("\r\n"));
    }

    /* ---- 链路：接口 / 带宽需求 / 链路预算 / DSC ---- */
    {
        DWORD aw = 0, ah = 0, ar = 0;
        double apclk = 0.0, needA8 = 0.0, needA10 = 0.0, top8 = 0.0, topPclk = 0.0, cap = 0.0;
        int tech = -1, k;
        const TCHAR *techName = _T("未知（该链路未上报）");
        BOOL techTypeCNote = FALSE;

        if (!g_edidFile[0]) get_active_signal(&aw, &ah, &ar, &apclk, &tech);
        switch (tech) {
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_HDMI: techName = _T("HDMI"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_DVI: techName = _T("DVI"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_DISPLAYPORT_EXTERNAL:
            techName = _T("DisplayPort（外接）"); techTypeCNote = TRUE; break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_DISPLAYPORT_EMBEDDED:
            techName = _T("DisplayPort（内置 / eDP）"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_UDI_EXTERNAL: techName = _T("UDI（外接）"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_UDI_EMBEDDED: techName = _T("UDI（内置）"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_MIRACAST: techName = _T("Miracast（无线）"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_INDIRECT_WIRED: techName = _T("间接显示（扩展坞 / USB 显示）"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_INDIRECT_VIRTUAL: techName = _T("虚拟显示"); break;
        case DISPLAYCONFIG_OUTPUT_TECHNOLOGY_INTERNAL: techName = _T("内置（面板直连）"); break;
        default: break;
        }
        if (tech >= 0)
            sb_addf(&sb, _T("  链路接口    : %s ｜ EDID 声明: %s\r\n"), techName,
                    iface_name(g_ep.ifCode));
        if (techTypeCNote)
            sb_addf(&sb, _T("                （USB-C / DP Alt Mode 与原生 DP 在 Windows 显示 API 下同为 DisplayPort，无法区分；")
                           _T("Type-C 只影响可用 lane 与带宽）\r\n"));
        if (g_ep.opmValid && g_ep.opmConnector >= 0)
            sb_addf(&sb, _T("                OPM 上报连接器类型: %s\r\n"), opm_conn_name(g_ep.opmConnector));

        if (ah && ar)
            sb_addf(&sb, _T("  活动信号    : %lu\u00d7%lu @ %luHz   像素率 %.1f MHz\r\n"),
                    (unsigned long)aw, (unsigned long)ah, (unsigned long)ar, apclk);
        if (apclk > 0) {
            needA8 = apclk * 24.0 / 1000.0;
            needA10 = apclk * 30.0 / 1000.0;
            sb_addf(&sb, _T("  带宽需求    : 当前活动信号 8bpc %.1f Gbps / 10bpc %.1f Gbps\r\n"),
                    needA8, needA10);
        }
        for (k = 0; k < g_ep.dtdN; k++) {
            double pc = g_ep.dtd[k].pclkHz / 1000.0;
            if (pc > topPclk) { topPclk = pc; }
        }
        if (topPclk > 0) {
            top8 = topPclk * 24.0 / 1000.0;
            sb_addf(&sb, _T("                最高已声明时序 %.1f MHz → 8bpc %.1f Gbps\r\n"), topPclk, top8);
        }

        /* 接口侧声明（仅 HDMI 有）：VSDB 的 TMDS 上限 / HF-SCDB 的 FRL 上限 */
        if (g_ep.maxFrl) {
            cap = 4.0 * g_ep.maxFrl * 16.0 / 18.0;
            sb_addf(&sb, _T("  接口能力    : HDMI FRL Max_FRL_Rate=%d → 约 %.1f Gbps（HF-SCDB 声明）\r\n"),
                    g_ep.maxFrl, cap);
        } else if (g_ep.maxTmds) {
            cap = g_ep.maxTmds * 30.0 / 1000.0;
            sb_addf(&sb, _T("  接口能力    : HDMI Max_TMDS_Clock=%d MHz → 约 %.1f Gbps（VSDB 声明）\r\n"),
                    g_ep.maxTmds, cap);
        }

        /* 实测明细（NVIDIA NVAPI；非 DP 链路或无 NVAPI 时不显示） */
        {
            BOOL haveNv = link_measured();
            if (haveNv) {
                TCHAR rn[32], rn2[32];
                nv_rate_name(g_nvLink.curRate, rn, 32);
                nv_rate_name(g_nvLink.maxRate, rn2, 32);
                sb_addf(&sb, _T("  链路实测    : NVIDIA NVAPI ｜ DPCD %s ｜ 当前 %s × %lu lane = %.2f Gbps\r\n"),
                        g_nvLink.dpcdVer ? _T("1.4") : _T("未上报"), rn,
                        (unsigned long)g_nvLink.curLanes, g_nvLink.curGbps);
                sb_addf(&sb, _T("                能力上限 %s × %lu lane = %.2f Gbps ｜ 当前 %s / %s\r\n"),
                        rn2, (unsigned long)g_nvLink.maxLanes, g_nvLink.maxGbps,
                        nv_bpc_name(g_nvLink.bpc), nv_color_name(g_nvLink.colorFormat));
            } else if (g_amdLink.ok) {
                double gb = 0.0;
                const TCHAR *rn = adlx_rate_name(g_amdLink.linkRate, &gb);
                sb_addf(&sb, _T("  链路实测    : AMD ADLX ｜ 当前 %s × %lu lane = %.2f Gbps\r\n"),
                        rn, (unsigned long)g_amdLink.lanes, g_amdLink.gbps);
            } else {
                sb_addf(&sb, _T("  链路实测    : 未取得（NVIDIA 走 NVAPI；AMD ADLX 默认关闭，需要时用 --adlx 开启）\r\n"));
                if (g_amdLink.note[0]) sb_addf(&sb, _T("                %s\r\n"), g_amdLink.note);
                if (g_amdLink.trace[0]) sb_addf(&sb, _T("                ADLX 步骤: %s\r\n"), g_amdLink.trace);
            }
        }

        /* 链路预算：实测有效带宽（若有）+ EDID 侧声明上限（0xFD 最大像素时钟） */
        {
            BOOL haveNv = link_measured();
            double e8 = g_ep.maxpclk > 0 ? g_ep.maxpclk * 24.0 / 1000.0 : 0.0;
            double e10 = g_ep.maxpclk > 0 ? g_ep.maxpclk * 30.0 / 1000.0 : 0.0;
            if (haveNv)
                sb_addf(&sb, _T("  链路预算    : 有效 %.2f Gbps（厂商 SDK 实测）"), g_nvLink.curGbps);
            else
                sb_addf(&sb, _T("  链路预算    : 实时链路参数在 DPCD，需厂商 SDK 才能读"));
            if (e8 > 0)
                sb_addf(&sb, _T(" ｜ EDID 声明上限：0xFD 最大像素时钟 %d MHz → 8bpc %.1f / 10bpc %.1f Gbps\r\n"),
                        g_ep.maxpclk, e8, e10);
            else
                sb_addf(&sb, _T(" ｜ EDID 未声明最大像素时钟\r\n"));
            if (!haveNv)
                sb_addf(&sb, _T("                参考档位（**非本机实测**）：DP1.2 HBR2 4lane≈17.3 / DP1.4 HBR3 4lane≈25.9 / "
                                "HBR3 2lane≈13.0 / HDMI2.0≈18 / HDMI2.1 FRL≈48 Gbps\r\n"));
            /* GPU 的 DP 输出代际不在 EDID 里，必须讲清楚以免被当成“检测到 DP1.2” */
            sb_addf(&sb, _T("  DP 版本说明 : EDID 里只有\u201c接口类型=DisplayPort\u201d，没有 GPU 的 DP 输出代际"
                            "（如 50 系 DP2.1 / 7900XT DP1.4）；上面\u201c参考档位\u201d只是常见链路预算，不是检测结果\r\n"));
        }

        /* 需求对照：当前活动信号与最高已声明时序谁更大 */
        if (needA8 <= 0.01 && top8 > 0)
            sb_addf(&sb, _T("  需求对照    : 最高已声明时序 %.1f Gbps(8bpc)（分析 EDID 文件，无活动信号）\r\n"),
                    top8);
        else if (needA8 > top8 + 0.01)
            sb_addf(&sb, _T("  需求对照    : 当前活动信号 %.1f Gbps(8bpc) ＞ 最高时序 %.1f Gbps，按前者判定\r\n"),
                    needA8, top8);
        else if (top8 > 0)
            sb_addf(&sb, _T("  需求对照    : 最高已声明时序 %.1f Gbps(8bpc) ≥ 当前活动信号 %.1f Gbps，按前者判定\r\n"),
                    top8, needA8);

        /* DSC：把“声明状态”与“判定结论”合并成一条（DP 不声明属正常，不算缺陷） */
        {
            double refMax = needA8 > top8 ? needA8 : top8;
            const TCHAR *decl = g_ep.hasDsc
                ? _T("EDID 已声明 DSC（HF-SCDB）")
                : _T("EDID 未声明 DSC（DP 的 DSC 写在 DPCD，EDID 不写属正常）");
            if (refMax > 0 && link_measured()) {
                if (refMax > g_nvMeasured + 0.01)
                    sb_addf(&sb, _T("  DSC 状态    : 必然启用（实测链路 %.2f Gbps < 需求 %.2f Gbps，无压缩传输不可能）｜%s\r\n"),
                            g_nvMeasured, refMax, decl);
                else
                    sb_addf(&sb, _T("  DSC 状态    : 未启用也能传输（实测链路 %.2f Gbps ≥ 需求 %.2f Gbps）｜%s\r\n"),
                            g_nvMeasured, refMax, decl);
            } else if (refMax > 0) {
                if (refMax > 48.0)
                    sb_addf(&sb, _T("  DSC 状态    : 推断必须启用（需求 %.1f Gbps 超过 HDMI2.1 FRL≈48 / DP1.4 HBR3 4lane≈25.9）｜%s\r\n"),
                            refMax, decl);
                else if (refMax > 25.92)
                    sb_addf(&sb, _T("  DSC 状态    : 推断需要（需求 %.1f Gbps 超过 DP1.4 HBR3 4lane≈25.9；HDMI 侧需 HDMI2.1≈48）｜%s\r\n"),
                            refMax, decl);
                else if (refMax > 17.28)
                    sb_addf(&sb, _T("  DSC 状态    : 推断需要（需求 %.1f Gbps 超过 DP1.2 档位参考值≈17.3，需 DP1.4 或 DSC）｜%s\r\n"),
                            refMax, decl);
                else
                    sb_addf(&sb, _T("  DSC 状态    : 无需 DSC（需求 %.1f Gbps，DP1.2 / HDMI2.0 即可容纳）｜%s\r\n"),
                            refMax, decl);
            } else {
                sb_addf(&sb, _T("  DSC 状态    : %s\r\n"), decl);
            }
        }
    }

    /* ---------- 二、最高时序 ---------- */
    sb_addf(&sb, _T("\r\n【二、最高时序（按像素时钟前 3）】\r\n"));
    top_timings_text(&sb, &g_ep);

    /* ---------- 三、逐块校验和 ---------- */
    sb_addf(&sb, _T("\r\n【三、逐块校验和】\r\n"));
    for (i = 0; i < g_ep.blocks; i++) {
        const BYTE *b = e + 128 * i;
        int s = 0, j;
        for (j = 0; j < 128; j++) s += b[j];
        s &= 0xFF;
        sb_addf(&sb, _T("  块 %d  %-18s %s\r\n"), i,
                i == 0 ? _T("基本块") : ext_tag_short(b[0]),
                s ? _T("\u2718 校验错误") : _T("\u2714 通过"));
    }

    /* ---------- 四、扩展块明细 ---------- */
    sb_addf(&sb, _T("\r\n【四、扩展块明细】\r\n"));
    if (g_ep.extN == 0) sb_addf(&sb, _T("  无扩展块。\r\n"));
    for (i = 0; i < g_ep.extN; i++) {
        ExtInfo *xi = &g_ep.ext[i];
        if (xi->tag == 0x02)
            sb_addf(&sb, _T("  块 %d: %s，数据块 %d 个，VIC %d 个，块内 DTD %d 个（声明原生 %d 个），音频块 %s\r\n"),
                    xi->idx, ext_tag_short(xi->tag), xi->dbN, xi->vicN, xi->dtdN,
                    xi->nativeDecl, xi->audio ? _T("有") : _T("无"));
        else if (xi->tag == 0x70 || xi->tag == 0x20 || xi->tag == 0x40)
            sb_addf(&sb, _T("  块 %d: %s，子块 %d 个，块内详细时序 %d 个\r\n"),
                    xi->idx, ext_tag_short(xi->tag), xi->sect, xi->timed);
        else
            sb_addf(&sb, _T("  块 %d: %s\r\n"), xi->idx, ext_tag_short(xi->tag));
    }
    if (g_ep.hasFreeSync) {
        int k;
        sb_addf(&sb, _T("  AMD FreeSync \u5382\u5546\u5757\uff08OUI 00-00-1A\uff0c%d \u5b57\u8282\uff09\uff1a")
                     _T("\u5782\u76f4\u533a\u95f4 %d-%d Hz\r\n"),
                g_ep.fsRawLen, g_ep.fsVMin, g_ep.fsVMax);
        sb_addf(&sb, _T("      \u539f\u59cb\u5b57\u8282: "));
        for (k = 0; k < g_ep.fsRawLen; k++) sb_addf(&sb, _T("%02X "), g_ep.fsRaw[k]);
        sb_addf(&sb, _T("\r\n      \uff08\u9664\u5782\u76f4\u533a\u95f4\u5916\u7684\u5b57\u8282\u4e3a\u5382\u5546\u79c1\u6709\uff0c\u672c\u5de5\u5177\u4e0d\u4f5c\u89e3\u91ca\uff09\r\n"));
    }
    if (g_ep.hasHdr)
        sb_addf(&sb, _T("  \u5757 %d: HDR \u9759\u6001\u5143\u6570\u636e\uff08\u6269\u5c55\u6807\u7b7e 0x06\uff09\uff1a")
                     _T("EOTF 0x%02X\uff0c\u9759\u6001\u5143\u6570\u636e 0x%02X\uff0c")
                     _T("\u4eae\u5ea6\u7801 %d/%d/%d\r\n"),
                g_ep.hdrBlk, g_ep.hdrEotf, g_ep.hdrStaticMeta,
                g_ep.hdrMaxLumCode, g_ep.hdrMinLumCode, g_ep.hdrMaxFALLCode);
    if (g_ep.vicN > 0) {
        TCHAR line[700];
        int shown = 0;
        line[0] = 0;
        for (i = 0; i < g_ep.vicN && shown < 10; i++) {
            TCHAR t[80], nm[40];
            vic_text(g_ep.vicList[i], nm, 40);
            XSNPRINTF(t, 80, _T("%sVIC %d(%s)"), shown ? _T(", ") : _T(""),
                      g_ep.vicList[i], nm);
            if (_tcslen(line) + _tcslen(t) < 640) _tcscat(line, t);
            shown++;
        }
        sb_addf(&sb, _T("  VIC 列表    : %s%s\r\n"), line,
                g_ep.vicN > shown ? _T(" …") : _T(""));
    }

    /* ---------- 五、读取来源核对 ---------- */
    sb_addf(&sb, _T("\r\n【五、读取来源核对】\r\n"));
    if (g_edidFile[0]) {
        sb_addf(&sb, _T("  报告来自文件: %s（未走注册表 / WMI 读取通道）\r\n"), g_edidFile);
    } else if (g_srcN == 0) {
        sb_addf(&sb, _T("  本次只用了单一路径读取（未记录到多路来源）。\r\n"));
    } else {
        if (g_srcN >= 2)
            sb_addf(&sb, _T("  %s 同一显示器 %d 路来源的基础块%s一致\r\n"),
                    g_srcConsistent ? _T("\u2714") : _T("\u2718"), g_srcN,
                    g_srcConsistent ? _T("") : _T("不"));
        else
            sb_addf(&sb, _T("  本次只记录到 1 路来源，无法做多源交叉核对：\r\n"));
        for (i = 0; i < g_srcN; i++)
            sb_addf(&sb, _T("    · %-52s %lu 字节\r\n"), g_src[i].note,
                    (unsigned long)g_src[i].len);
        if (g_srcN == 1)
            sb_addf(&sb, _T("    提示：注册表直读 / SetupAPI / WMI 三路都成功时才能交叉核对；\r\n")
                         _T("    以管理员身份运行有时能让更多来源读到 EDID。\r\n"));
    }

    /* ---------- 六、系统模式对照 ---------- */
    sb_addf(&sb, _T("\r\n【六、系统模式列表对照】\r\n"));
    if (g_edidFile[0])
        sb_addf(&sb, _T("  （文件模式：系统模式列表属于本机显示器，与本文件未必对应，仅供参考）\r\n"));
    sb_addf(&sb, _T("  系统提供 %d 个 32 位模式，其中 %d 个 EDID 未声明：\r\n"),
            g_allCount, g_ep.sysUndeclared);
    {
        int shown = 0;
        for (i = 0; i < g_allCount && shown < 12; i++)
            if (!edid_contains(g_all[i].w, g_all[i].h, g_all[i].freq)) {
                sb_addf(&sb, _T("      \u26a0 %lu\u00d7%lu @ %luHz\r\n"),
                        (unsigned long)g_all[i].w, (unsigned long)g_all[i].h,
                        (unsigned long)g_all[i].freq);
                shown++;
            }
        if (g_ep.sysUndeclared > shown)
            sb_addf(&sb, _T("      …… 另有 %d 个未列出\r\n"), g_ep.sysUndeclared - shown);
        if (g_ep.sysUndeclared == 0)
            sb_addf(&sb, _T("      \u2714 系统模式全部在 EDID 声明范围内\r\n"));
    }
    sb_addf(&sb, _T("  EDID 声明了 %d 个模式，其中 %d 个系统未提供：\r\n"),
            g_edidCount, g_ep.edidUnprovided);
    {
        int shown = 0;
        for (i = 0; i < g_edidCount && shown < 8; i++)
            if (!sys_has_mode(g_edid[i].w, g_edid[i].h, g_edid[i].freq)) {
                sb_addf(&sb, _T("      · %lu\u00d7%lu @ %luHz（%s）\r\n"),
                        (unsigned long)g_edid[i].w, (unsigned long)g_edid[i].h,
                        (unsigned long)g_edid[i].freq, edid_src_label(g_edid[i].src));
                shown++;
            }
        if (g_ep.edidUnprovided == 0)
            sb_addf(&sb, _T("      \u2714 EDID 声明的模式系统都提供了\r\n"));
    }
    sb_addf(&sb, _T("  本轮勾选 %d 组，其中 %d 组 EDID 未声明\r\n"),
            g_ep.selTotal, g_ep.selUndeclared);

    /* ---------- 七、实际生效 vs EDID 声明（对照表） ---------- */
    sb_addf(&sb, _T("\r\n【七、实际生效 vs EDID 声明（对照表）】\r\n"));
    sb_addf(&sb, _T("  %-24s %-9s %-9s %s\r\n"),
            _T("时序（分辨率×刷新率）"), _T("系统可切"), _T("EDID声明"), _T("结论"));
    {
        int shown = 0, total = 0;
        for (i = 0; i < g_allCount; i++) {
            TCHAR ts[48];
            int inEdid = edid_contains(g_all[i].w, g_all[i].h, g_all[i].freq);
            total++;
            if (shown >= 40) continue;
            XSNPRINTF(ts, sizeof(ts) / sizeof(TCHAR), _T("%lu\u00d7%lu @ %luHz"),
                      (unsigned long)g_all[i].w, (unsigned long)g_all[i].h,
                      (unsigned long)g_all[i].freq);
            sb_addf(&sb, _T("  %-24s %-9s %-9s %s\r\n"), ts,
                    _T("\u2714"), inEdid ? _T("\u2714") : _T("\u2718"),
                    inEdid ? _T("一致") : _T("系统有、EDID 未声明"));
            shown++;
        }
        if (total > shown)
            sb_addf(&sb, _T("  …… 另有 %d 个系统模式未列出\r\n"), total - shown);

        shown = 0; total = 0;
        for (i = 0; i < g_edidCount; i++) {
            TCHAR ts[48];
            if (sys_has_mode(g_edid[i].w, g_edid[i].h, g_edid[i].freq)) continue;
            total++;
            if (shown >= 20) continue;
            XSNPRINTF(ts, sizeof(ts) / sizeof(TCHAR), _T("%lu\u00d7%lu @ %luHz"),
                      (unsigned long)g_edid[i].w, (unsigned long)g_edid[i].h,
                      (unsigned long)g_edid[i].freq);
            sb_addf(&sb, _T("  %-24s %-9s %-9s %s\r\n"), ts,
                    _T("\u2718"), _T("\u2714"), _T("EDID 声明、系统未提供"));
            shown++;
        }
        if (total > shown)
            sb_addf(&sb, _T("  …… 另有 %d 项未列出\r\n"), total - shown);
    }

    /* ---------- 八、EDID 声明模式清单 ---------- */
    sb_addf(&sb, _T("\r\n【八、EDID 声明模式清单】\r\n"));
    {
        int eN = 0, sN = 0, dN = 0, vN = 0, iN = 0, fN = 0, k2;
        for (k2 = 0; k2 < g_edidCount; k2++) {
            switch (g_edid[k2].src) {
            case 'E': eN++; break;
            case 'S': sN++; break;
            case 'D': case 'T': dN++; break;
            case 'V': vN++; break;
            case 'I': case '7': iN++; break;
            default:  fN++; break;
            }
        }
        sb_addf(&sb, _T("  共 %d 个：已建立 %d / 标准 %d / 详细 %d / CTA VIC %d / DisplayID %d / 公式 %d\r\n"),
                g_edidCount, eN, sN, dN, vN, iN, fN);
        for (k2 = 0; k2 < g_edidCount; k2++) {
            const TCHAR *tagSrc =
                g_edid[k2].src == 'E' ? _T("已建立时序") :
                g_edid[k2].src == 'S' ? _T("标准时序") :
                g_edid[k2].src == 'D' ? _T("基块详细时序") :
                g_edid[k2].src == 'T' ? _T("CTA详细时序") :
                g_edid[k2].src == 'V' ? _T("CTA VIC") :
                g_edid[k2].src == 'I' ? _T("DisplayID Type I") :
                g_edid[k2].src == '7' ? _T("DisplayID Type VII") : _T("DisplayID 公式");
            sb_addf(&sb, _T("    %lu\u00d7%lu @ %luHz   %s\r\n"),
                    (unsigned long)g_edid[k2].w, (unsigned long)g_edid[k2].h,
                    (unsigned long)g_edid[k2].freq, tagSrc);
        }
    }

    /* ---------- 九、规则与声明 ---------- */
    sb_addf(&sb, _T("\r\n【九、规则与声明】\r\n"));
    sb_addf(&sb, _T("  已实现规则：EDID-001..045（结构与一致性）、EDID-051..056（读取来源与系统对照）\r\n"));
    sb_addf(&sb, _T("  本次共列出 %d 条发现：错误 %d / 警告 %d / 提示 %d；未列出的规则视为通过。\r\n"),
            g_findN, g_ep.nErr, g_ep.nWarn, g_ep.nInfo);
    sb_addf(&sb, _T("  本工具做结构与一致性检查，不替代 VESA / HDMI 认证测试；\r\n"));
    sb_addf(&sb, _T("  厂商专用块里的具体能力（例如精确的 FreeSync 区间）以官方工具为准。\r\n"));

    g_reportLen = (int)sb.len;
}

static void report_append(const TCHAR *txt)
{
    size_t cap = sizeof(g_report) / sizeof(TCHAR);
    size_t cur = _tcslen(g_report);
    size_t n = _tcslen(txt);
    if (cur + 1 >= cap) return;
    if (cur + n + 1 > cap) n = cap - cur - 1;
    memcpy(g_report + cur, txt, n * sizeof(TCHAR));
    g_report[cur + n] = 0;
    g_reportLen = (int)(cur + n);
}

/* ==================================================================== */
/*  EDID 文件读取 / 基线保存与对比 / HTML 报告                            */
/* ==================================================================== */

static BOOL edid_load_file(const TCHAR *path)
{
    HANDLE hf; DWORD rd = 0;
    static const BYTE hdr[8] = { 0x00,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0x00 };
    g_rawLen = 0;
    hf = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
                     FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) return FALSE;
    if (!ReadFile(hf, g_rawEdid, sizeof(g_rawEdid), &rd, NULL)) rd = 0;
    CloseHandle(hf);
    /* 只接受“看起来是 EDID”的文件：块头正确、长度是 128 的整数倍。
       这条校验挡住过一次严重误判——入口桥接把完整命令行传了进来，
       程序把自己的 exe 当 EDID 解析，整份报告都是垃圾数据。 */
    if (rd < 128 || (rd % 128) != 0) return FALSE;
    if (memcmp(g_rawEdid, hdr, 8) != 0) return FALSE;
    g_rawLen = rd;
    return TRUE;
}

static void baseline_path(TCHAR *out, int cch)
{
    TCHAR exe[MAX_PATH];
    if (GetModuleFileName(NULL, exe, MAX_PATH)) {
        TCHAR *slash = _tcsrchr(exe, _T('\\'));
        if (slash) {
            *(slash + 1) = 0;
            XSNPRINTF(out, cch, _T("%sedid_baseline.bin"), exe);
            return;
        }
    }
    if (GetTempPath(cch, out)) _tcscat(out, _T("edid_baseline.bin"));
    else XSNPRINTF(out, cch, _T("edid_baseline.bin"));
}

static void save_baseline(HWND hwnd)
{
    TCHAR path[MAX_PATH]; HANDLE hf; DWORD wr = 0; TCHAR msg[700];
    if (g_rawLen < 128) {
        MessageBox(hwnd, _T("当前没有可保存的 EDID，请先点“重新读取 EDID(&R)”。"),
                   _T("存为基线"), MB_OK | MB_ICONINFORMATION);
        return;
    }
    baseline_path(path, MAX_PATH);
    hf = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) {
        MessageBox(hwnd, _T("无法写入基线文件（可能没有写权限）。"),
                   _T("存为基线"), MB_OK | MB_ICONWARNING);
        return;
    }
    WriteFile(hf, g_rawEdid, g_rawLen, &wr, NULL);
    CloseHandle(hf);
    XSNPRINTF(msg, sizeof(msg) / sizeof(TCHAR),
              _T("已把当前 EDID（%lu 字节）存为基线：\n\n%s\n\n")
              _T("改显示器固件 / 时序之后，再点“对比基线”即可列出差异清单。"),
              (unsigned long)g_rawLen, path);
    MessageBox(hwnd, msg, _T("存为基线"), MB_OK | MB_ICONINFORMATION);
}

/* 在数组里找同一时序（分辨率 + 隔行 + 刷新率 ±0.02Hz） */
static int find_timing(DtdT *arr, int n, DtdT *t)
{
    int i;
    for (i = 0; i < n; i++)
        if (arr[i].ha == t->ha && arr[i].va == t->va &&
            arr[i].interlaced == t->interlaced &&
            fabs(arr[i].hz - t->hz) < 0.02) return i;
    return -1;
}
static int vic_in_list(int *list, int n, int vic)
{
    int i;
    for (i = 0; i < n; i++) if (list[i] == vic) return 1;
    return 0;
}

static void diff_baseline(HWND hwnd)
{
    TCHAR path[MAX_PATH];
    BYTE buf[1024];
    DWORD len = 0, rd = 0;
    HANDLE hf;
    EdidParsed bc;
    SB sb;
    int i, n = 0;

    if (g_rawLen < 128) {
        MessageBox(hwnd, _T("当前没有可对比的 EDID，请先点“重新读取 EDID(&R)”。"),
                   _T("对比基线"), MB_OK | MB_ICONINFORMATION);
        return;
    }
    baseline_path(path, MAX_PATH);
    hf = CreateFile(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
                    FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) {
        MessageBox(hwnd, _T("还没有基线文件（edid_baseline.bin）。\n\n")
                         _T("请先在“EDID 检查”页点“存为基线”保存一份当前 EDID。"),
                   _T("对比基线"), MB_OK | MB_ICONINFORMATION);
        return;
    }
    ReadFile(hf, buf, sizeof(buf), &rd, NULL);
    CloseHandle(hf);
    if (rd < 128) {
        MessageBox(hwnd, _T("基线文件太小，不是有效的 EDID。"),
                   _T("对比基线"), MB_OK | MB_ICONWARNING);
        return;
    }
    len = rd;

    g_findQuiet = 1;
    edid_parse_all(buf, len, &bc);
    g_findQuiet = 0;

    sb_init(&sb, g_diff, sizeof(g_diff) / sizeof(TCHAR));
    sb_addf(&sb, _T("\r\n\r\n======================================================================\r\n"));
    sb_addf(&sb, _T("与基线 EDID 的差异对比\r\n"));
    sb_addf(&sb, _T("======================================================================\r\n"));
    sb_addf(&sb, _T("基线文件 : %s（%lu 字节 = %d 块）\r\n"), path, (unsigned long)len, (int)(len / 128));
    sb_addf(&sb, _T("当前 EDID: %lu 字节 = %d 块\r\n"), (unsigned long)g_rawLen, g_ep.blocks);
    sb_addf(&sb, _T("----------------------------------------------------------------------\r\n"));

    /* 身份字段 */
    if (_tcscmp(g_ep.mfg, bc.mfg) != 0 || g_ep.prod != bc.prod) {
        sb_addf(&sb, _T("  · 厂商/产品代码 : %s 0x%04X  ->  %s 0x%04X\r\n"),
                bc.mfg, bc.prod, g_ep.mfg, g_ep.prod); n++;
    }
    if (g_ep.serial != bc.serial || _tcscmp(g_ep.serialStr, bc.serialStr) != 0) {
        sb_addf(&sb, _T("  · 序列号       : %lu “%s”  ->  %lu “%s”\r\n"),
                (unsigned long)bc.serial, bc.serialStr,
                (unsigned long)g_ep.serial, g_ep.serialStr); n++;
    }
    if (g_ep.year != bc.year || g_ep.week != bc.week) {
        sb_addf(&sb, _T("  · 生产日期     : %d 年第 %d 周  ->  %d 年第 %d 周\r\n"),
                bc.year, bc.week, g_ep.year, g_ep.week); n++;
    }
    if (g_ep.version != bc.version || g_ep.revision != bc.revision) {
        sb_addf(&sb, _T("  · EDID 版本    : %d.%d  ->  %d.%d\r\n"),
                bc.version, bc.revision, g_ep.version, g_ep.revision); n++;
    }
    if (_tcscmp(g_ep.name, bc.name) != 0) {
        sb_addf(&sb, _T("  · 显示器名     : “%s”  ->  “%s”\r\n"), bc.name, g_ep.name); n++;
    }
    if (fabs(g_ep.diagInch - bc.diagInch) > 0.05 || g_ep.sizeH != bc.sizeH || g_ep.sizeV != bc.sizeV) {
        sb_addf(&sb, _T("  · 屏幕尺寸     : %dx%d cm(%.1f\")  ->  %dx%d cm(%.1f\")\r\n"),
                bc.sizeH, bc.sizeV, bc.diagInch, g_ep.sizeH, g_ep.sizeV, g_ep.diagInch); n++;
    }
    if (g_ep.blocks != bc.blocks || g_ep.extCount != bc.extCount) {
        sb_addf(&sb, _T("  · 块数/声明扩展: %d 块(声明 %d)  ->  %d 块(声明 %d)\r\n"),
                bc.blocks, bc.extCount, g_ep.blocks, g_ep.extCount); n++;
    }
    if (g_ep.csumOk != bc.csumOk || g_ep.extBadCsum != bc.extBadCsum) {
        sb_addf(&sb, _T("  · 校验和       : 基本块 %s / 扩展块错误 %d  ->  基本块 %s / 扩展块错误 %d\r\n"),
                bc.csumOk ? _T("通过") : _T("错误"), bc.extBadCsum,
                g_ep.csumOk ? _T("通过") : _T("错误"), g_ep.extBadCsum); n++;
    }
    if (g_ep.vmin != bc.vmin || g_ep.vmax != bc.vmax || g_ep.hmin != bc.hmin ||
        g_ep.hmax != bc.hmax || g_ep.maxpclk != bc.maxpclk) {
        sb_addf(&sb, _T("  · 范围限制     : %d-%d Hz / %d-%d kHz / 最大 %d MHz  ->  ")
                     _T("%d-%d Hz / %d-%d kHz / 最大 %d MHz\r\n"),
                bc.vmin, bc.vmax, bc.hmin, bc.hmax, bc.maxpclk,
                g_ep.vmin, g_ep.vmax, g_ep.hmin, g_ep.hmax, g_ep.maxpclk); n++;
    }
    if (g_ep.prefTiming != bc.prefTiming) {
        sb_addf(&sb, _T("  · 首选时序位   : %s  ->  %s\r\n"),
                bc.prefTiming ? _T("置位") : _T("未置位"),
                g_ep.prefTiming ? _T("置位") : _T("未置位")); n++;
    }
    if (g_ep.ctaRev != bc.ctaRev || g_ep.svdN != bc.svdN) {
        sb_addf(&sb, _T("  · CTA 能力     : rev%d / VIC %d  ->  rev%d / VIC %d\r\n"),
                bc.ctaRev, bc.svdN, g_ep.ctaRev, g_ep.svdN); n++;
    }
    if (g_ep.vrrMin != bc.vrrMin || g_ep.vrrMax != bc.vrrMax) {
        sb_addf(&sb, _T("  · VRR 区间     : %d-%d Hz  ->  %d-%d Hz\r\n"),
                bc.vrrMin, bc.vrrMax, g_ep.vrrMin, g_ep.vrrMax); n++;
    }
    if (g_ep.maxFrl != bc.maxFrl || g_ep.maxTmds != bc.maxTmds) {
        sb_addf(&sb, _T("  · 链路能力     : MaxFRL %d Gbps/lane · MaxTMDS %d MHz  ->  ")
                     _T("MaxFRL %d Gbps/lane · MaxTMDS %d MHz\r\n"),
                bc.maxFrl, bc.maxTmds, g_ep.maxFrl, g_ep.maxTmds); n++;
    }
    if (g_ep.hasHdr != bc.hasHdr || g_ep.hasDsc != bc.hasDsc ||
        g_ep.hasFreeSync != bc.hasFreeSync || g_ep.hasHdmiF != bc.hasHdmiF) {
        TCHAR a[120], b2[120];
        a[0] = 0; b2[0] = 0;
        if (bc.hasFreeSync) _tcscat(a, _T("FreeSync "));
        if (bc.hasHdmiF) _tcscat(a, _T("HDMI-F "));
        if (bc.hasHdr) _tcscat(a, _T("HDR "));
        if (bc.hasDsc) _tcscat(a, _T("DSC"));
        if (g_ep.hasFreeSync) _tcscat(b2, _T("FreeSync "));
        if (g_ep.hasHdmiF) _tcscat(b2, _T("HDMI-F "));
        if (g_ep.hasHdr) _tcscat(b2, _T("HDR "));
        if (g_ep.hasDsc) _tcscat(b2, _T("DSC"));
        sb_addf(&sb, _T("  · 扩展能力     : %s  ->  %s\r\n"),
                a[0] ? a : _T("（无）"), b2[0] ? b2 : _T("（无）")); n++;
    }
    if (g_ep.estN != bc.estN || g_ep.stdN != bc.stdN) {
        sb_addf(&sb, _T("  · 时序数量     : 已建立 %d / 标准 %d  ->  已建立 %d / 标准 %d\r\n"),
                bc.estN, bc.stdN, g_ep.estN, g_ep.stdN); n++;
    }

    /* 新增 / 消失的 DTD */
    for (i = 0; i < g_ep.dtdN; i++)
        if (find_timing(bc.dtd, bc.dtdN, &g_ep.dtd[i]) < 0) {
            sb_addf(&sb, _T("  ＋ 新增时序     : %s（%.2f MHz）\r\n"),
                    g_ep.dtd[i].name, g_ep.dtd[i].pclkHz / 1000.0); n++;
        }
    for (i = 0; i < bc.dtdN; i++)
        if (find_timing(g_ep.dtd, g_ep.dtdN, &bc.dtd[i]) < 0) {
            sb_addf(&sb, _T("  － 消失时序     : %s（%.2f MHz）\r\n"),
                    bc.dtd[i].name, bc.dtd[i].pclkHz / 1000.0); n++;
        }

    /* 新增 / 消失的 VIC */
    for (i = 0; i < g_ep.vicN; i++) {
        TCHAR nm[40];
        if (vic_in_list(bc.vicList, bc.vicN, g_ep.vicList[i])) continue;
        if (i > 0 && vic_in_list(g_ep.vicList, i, g_ep.vicList[i])) continue;   /* 去重 */
        vic_text(g_ep.vicList[i], nm, 40);
        sb_addf(&sb, _T("  ＋ 新增 VIC     : %d（%s）\r\n"), g_ep.vicList[i], nm); n++;
    }
    for (i = 0; i < bc.vicN; i++) {
        TCHAR nm[40];
        if (vic_in_list(g_ep.vicList, g_ep.vicN, bc.vicList[i])) continue;
        if (i > 0 && vic_in_list(bc.vicList, i, bc.vicList[i])) continue;
        vic_text(bc.vicList[i], nm, 40);
        sb_addf(&sb, _T("  － 消失 VIC     : %d（%s）\r\n"), bc.vicList[i], nm); n++;
    }

    sb_addf(&sb, _T("----------------------------------------------------------------------\r\n"));
    if (n == 0)
        sb_addf(&sb, _T("结论: \u2714 当前 EDID 与基线完全一致（逐字段、逐时序、逐 VIC 比较无差异）。\r\n"));
    else
        sb_addf(&sb, _T("结论: 共 %d 处差异，请逐条确认是本次固件改动的预期结果。\r\n"), n);

    report_append(g_diff);
    show_report();
    {
        TCHAR t[200];
        XSNPRINTF(t, 200, _T("已与基线对比：%s"), n ? _T("发现差异，详见报告末尾") : _T("完全一致"));
        set_status_line(0, t);
    }
}

/* ==================================================================== */
/*  HTML 报告（可交付文件）                                              */
/* ==================================================================== */
typedef struct { char *p; size_t cap, len; } CB;

static void cb_init(CB *c, size_t cap)
{
    c->cap = cap ? cap : 1;
    c->p = (char *)malloc(c->cap);
    c->len = 0;
    if (c->p) c->p[0] = 0;
}
static void cb_add(CB *c, const char *fmt, ...)
{
    va_list ap; int n;
    if (!c->p || c->len + 1 >= c->cap) return;
    va_start(ap, fmt);
    n = _vsnprintf(c->p + c->len, c->cap - c->len - 1, fmt, ap);
    va_end(ap);
    if (n < 0) { c->p[c->cap - 1] = 0; c->len = strlen(c->p); return; }
    c->len += (size_t)n;
    if (c->len >= c->cap) c->len = c->cap - 1;
    c->p[c->len] = 0;
}
static void cb_esc(CB *c, const char *s)
{
    for (; *s; s++) {
        if (*s == '<') cb_add(c, "&lt;");
        else if (*s == '>') cb_add(c, "&gt;");
        else if (*s == '&') cb_add(c, "&amp;");
        else if (*s == '"') cb_add(c, "&quot;");
        else cb_add(c, "%c", *s);
    }
}
/* 宽字符串（TCHAR）转 UTF-8 后再转义 */
static void cb_addw(CB *c, const TCHAR *w)
{
    char buf[1024];
    int n = WideCharToMultiByte(CP_UTF8, 0, w, -1, buf, sizeof(buf), NULL, NULL);
    if (n > 0) cb_esc(c, buf);
}

static void export_html(HWND hwnd)
{
    TCHAR path[MAX_PATH], base[MAX_PATH];
    int u8n;
    char *txt;
    CB c;
    HANDLE hf; DWORD wr = 0;
    const BYTE bom[3] = { 0xEF, 0xBB, 0xBF };

    if (g_reportLen <= 0) edid_check();
    if (g_report[0] == 0) {
        if (!g_quietExport) MessageBox(hwnd, _T("报告为空，请先“重新校验”。"), _T("导出 HTML"),
                   MB_OK | MB_ICONINFORMATION);
        return;
    }
    if (GetModuleFileName(NULL, path, MAX_PATH)) {
        TCHAR *slash = _tcsrchr(path, _T('\\'));
        if (slash) { *(slash + 1) = 0; _tcscpy(base, path); }
        else _tcscpy(base, _T(""));
    } else base[0] = 0;
    XSNPRINTF(path, MAX_PATH, _T("%sedid_report.html"), base);

    u8n = WideCharToMultiByte(CP_UTF8, 0, g_report, -1, NULL, 0, NULL, NULL);
    if (u8n <= 0) return;
    txt = (char *)malloc((size_t)u8n + 1);
    if (!txt) return;
    WideCharToMultiByte(CP_UTF8, 0, g_report, -1, txt, u8n, NULL, NULL);

    cb_init(&c, (size_t)u8n * 12 + 20000);
    if (!c.p) { free(txt); return; }

    cb_add(&c, "<!DOCTYPE html>\n<html lang=\"zh-CN\"><head><meta charset=\"utf-8\">\n");
    cb_add(&c, "<title>EDID 校验报告 - ");
    {
        char nm[256];
        WideCharToMultiByte(CP_UTF8, 0, g_ep.name[0] ? g_ep.name : g_monitorName, -1, nm, 256, NULL, NULL);
        cb_esc(&c, nm);
    }
    cb_add(&c, "</title>\n<style>\n"
               "body{font-family:'Microsoft YaHei UI',system-ui,sans-serif;margin:0;padding:24px 28px;"
               "background:#f6f7f9;color:#1c1f23}\n"
               "h1{font-size:20px;margin:0 0 4px}\n"
               ".meta{color:#5a626b;font-size:13px;margin-bottom:14px}\n"
               ".verdict{display:inline-block;padding:8px 14px;border-radius:8px;font-weight:600;margin:6px 0 16px}\n"
               ".v-err{background:#fde8e8;color:#a11a1a;border:1px solid #f3b8b8}\n"
               ".v-warn{background:#fff5e0;color:#8a5a00;border:1px solid #f0d9a8}\n"
               ".v-ok{background:#e8f6ec;color:#186b33;border:1px solid #b6e0c4}\n"
               "table{border-collapse:collapse;width:100%;background:#fff;font-size:13px;"
               "box-shadow:0 1px 2px rgba(0,0,0,.06)}\n"
               "th,td{border:1px solid #e3e6ea;padding:7px 9px;text-align:left;vertical-align:top}\n"
               "th{background:#eef1f4;font-weight:600}\n"
               ".lv{white-space:nowrap;font-weight:600}\n"
               ".lv-err{color:#c62828}.lv-warn{color:#a86a00}.lv-info{color:#1565c0}\n"
               "pre{background:#fff;border:1px solid #e3e6ea;border-radius:6px;padding:14px;"
               "font-family:Consolas,'Courier New',monospace;font-size:12.5px;line-height:1.5;"
               "white-space:pre-wrap;word-break:break-all}\n"
               "footer{color:#7b838c;font-size:12px;margin-top:18px}\n"
               "</style></head><body>\n");
    cb_add(&c, "<h1>EDID 校验报告</h1>\n");
    {
        char line[700];
        XSNPRINTF(g_diff, sizeof(g_diff) / sizeof(TCHAR), _T(""));
        WideCharToMultiByte(CP_UTF8, 0, g_ep.name[0] ? g_ep.name : g_monitorName, -1,
                            line, 400, NULL, NULL);
        cb_add(&c, "<div class=\"meta\">显示器：");
        cb_esc(&c, line);
        if (sel_dev()) {
            cb_add(&c, "　接口：");
            cb_esc(&c, sel_dev());
        }
        cb_add(&c, "　%lu 字节 / %d 块", (unsigned long)g_rawLen, g_ep.blocks);
        if (g_ep.mfg[0]) {
            cb_add(&c, "　");
            cb_addw(&c, g_ep.mfg);
            cb_add(&c, " 0x%04X", g_ep.prod);
        }
        cb_add(&c, "</div>\n");
    }
    /* 结论徽标 */
    if (g_ep.nErr)
        cb_add(&c, "<div class=\"verdict v-err\">结论：不合格　错误 %d / 警告 %d / 提示 %d</div>\n",
               g_ep.nErr, g_ep.nWarn, g_ep.nInfo);
    else if (g_ep.nWarn)
        cb_add(&c, "<div class=\"verdict v-warn\">结论：有条件通过　错误 %d / 警告 %d / 提示 %d</div>\n",
               g_ep.nErr, g_ep.nWarn, g_ep.nInfo);
    else
        cb_add(&c, "<div class=\"verdict v-ok\">结论：通过　错误 0 / 警告 0 / 提示 %d</div>\n",
               g_ep.nInfo);

    /* 问题清单表 */
    cb_add(&c, "<table><tr><th>级别</th><th>编号</th><th>发现</th><th>位置</th><th>建议</th></tr>\n");
    if (g_findN == 0)
        cb_add(&c, "<tr><td colspan=\"5\">所有已实现规则全部通过。</td></tr>\n");
    {
        int sev, k;
        char buf[1200], lv[32];
        for (sev = SEV_ERR; sev >= SEV_INFO; sev--)
            for (k = 0; k < g_findN; k++) {
                Finding *f = &g_find[k];
                if (f->sev != sev) continue;
                WideCharToMultiByte(CP_UTF8, 0, sev_name(f->sev), -1, lv, 32, NULL, NULL);
                cb_add(&c, "<tr><td class=\"lv lv-%s\">%s</td><td>",
                       f->sev == SEV_ERR ? "err" : (f->sev == SEV_WARN ? "warn" : "info"), lv);
                WideCharToMultiByte(CP_UTF8, 0, f->code, -1, buf, 200, NULL, NULL);
                cb_esc(&c, buf);
                cb_add(&c, "</td><td>");
                WideCharToMultiByte(CP_UTF8, 0, f->msg, -1, buf, 1200, NULL, NULL);
                cb_esc(&c, buf);
                cb_add(&c, "</td><td>");
                WideCharToMultiByte(CP_UTF8, 0, f->where, -1, buf, 200, NULL, NULL);
                cb_esc(&c, buf);
                cb_add(&c, "</td><td>");
                WideCharToMultiByte(CP_UTF8, 0, f->hint, -1, buf, 1200, NULL, NULL);
                cb_esc(&c, buf);
                cb_add(&c, "</td></tr>\n");
            }
    }
    cb_add(&c, "</table>\n<h2 style=\"font-size:15px;margin:20px 0 6px\">完整校验明细</h2>\n<pre>");
    {
        /* 逐行输出，按前缀着色 */
        char *line = txt;
        while (*line) {
            char *nl = strchr(line, '\n');
            size_t ln = nl ? (size_t)(nl - line) : strlen(line);
            int opened = 0;
            if (ln && line[ln - 1] == '\r') ln--;
            if (strncmp(line, "  \xE2\x9C\x98", strlen("  \xE2\x9C\x98")) == 0) {
                cb_add(&c, "<span style=\"color:#c62828\">"); opened = 1;
            } else if (strncmp(line, "  \xE2\x9A\xA0", strlen("  \xE2\x9A\xA0")) == 0) {
                cb_add(&c, "<span style=\"color:#a86a00\">"); opened = 1;
            } else if (strncmp(line, "  \xE2\x84\xB9", strlen("  \xE2\x84\xB9")) == 0) {
                cb_add(&c, "<span style=\"color:#1565c0\">"); opened = 1;
            } else if (strncmp(line, "【", 3) == 0) {
                cb_add(&c, "<span style=\"color:#0b5fa5;font-weight:600\">"); opened = 1;
            }
            cb_add(&c, "%.*s", (int)ln, line);
            if (opened) cb_add(&c, "</span>");
            cb_add(&c, "\n");
            if (!nl) break;
            line = nl + 1;
        }
    }
    cb_add(&c, "</pre>\n<footer>由 Auto Timing 32 生成　·　本报告为结构与一致性检查，"
               "不替代 VESA / HDMI 认证测试。</footer>\n</body></html>\n");

    hf = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    free(txt);
    if (hf == INVALID_HANDLE_VALUE) {
        free(c.p);
        if (!g_quietExport) MessageBox(hwnd, _T("无法写入 HTML 报告（可能没有写权限）。"),
                   _T("导出 HTML"), MB_OK | MB_ICONWARNING);
        return;
    }
    WriteFile(hf, bom, 3, &wr, NULL);
    WriteFile(hf, c.p, (DWORD)c.len, &wr, NULL);
    CloseHandle(hf);
    free(c.p);
    ShellExecuteW(NULL, L"open", path, NULL, NULL, SW_SHOWNORMAL);
    {
        TCHAR msg[700];
        XSNPRINTF(msg, sizeof(msg) / sizeof(TCHAR),
                  _T("已生成 HTML 报告并尝试用浏览器打开：\n\n%s"), path);
        if (!g_quietExport) MessageBox(hwnd, msg, _T("导出 HTML"), MB_OK | MB_ICONINFORMATION);
    }
}

static void show_report(void)
{
    if (!g_repEdit) return;
    SetWindowText(g_repEdit, g_report);
    SendMessage(g_repEdit, EM_SETSEL, 0, 0);
    SendMessage(g_repEdit, EM_SCROLLCARET, 0, 0);
}

/* 导出检查报告（UTF-16 带 BOM，记事本可直接打开） */
/* ==================================================================== */
/*  AMD ADLX 探测（安全版：只做加载与初始化，不调用任何虚表方法）          */
/*  依据官方头文件 ADLX.h：库名 amdadlx64.dll / amdadlx32.dll，           */
/*  入口 ADLXQueryVersion / ADLXInitialize（ADLX_CDECL_CALL = cdecl）。   */
/*  线路读取（IADLXDisplayConnectivityExperience.GetDPLinkRate 等）与       */
/*  HDCP（IADLXDisplayHDCP.IsSupported/IsEnabled）留待真机确认库存在后接入。 */
/* ==================================================================== */
/* ==================================================================== */
/*  报告一键打包：ZIP（DEFLATE 压缩，无外部依赖）                          */
/*  用途：txt + html + EDID 二进制 + 诊断文件 + info.txt 打成一个包，      */
/*        方便“把报告发我”这种流程（散文件容易漏、也容易被聊天工具改名）。 */
/* ==================================================================== */
static unsigned long g_crcTab[256];
static BOOL g_crcInit = FALSE;

static void crc32_init(void)
{
    unsigned long c;
    int n, k;
    for (n = 0; n < 256; n++) {
        c = (unsigned long)n;
        for (k = 0; k < 8; k++) c = (c & 1UL) ? (0xEDB88320UL ^ (c >> 1)) : (c >> 1);
        g_crcTab[n] = c;
    }
    g_crcInit = TRUE;
}

static unsigned long crc32_of(const BYTE *d, DWORD n)
{
    unsigned long c = 0xFFFFFFFFUL;
    DWORD i;
    if (!g_crcInit) crc32_init();
    for (i = 0; i < n; i++) c = g_crcTab[(c ^ d[i]) & 0xFF] ^ (c >> 8);
    return c ^ 0xFFFFFFFFUL;
}

/* ---------- DEFLATE（固定霍夫曼 + LZ77 哈希链）：把报告文本压到 1/3 左右 ---------- */
typedef struct { BYTE *out; size_t cap, len; unsigned bitBuf; int bitCnt; } Defl;

static void defl_put(Defl *d, unsigned val, int n)
{
    d->bitBuf |= (val << d->bitCnt);
    d->bitCnt += n;
    while (d->bitCnt >= 8) {
        if (d->len < d->cap) d->out[d->len] = (BYTE)(d->bitBuf & 0xFF);
        d->len++;
        d->bitBuf >>= 8;
        d->bitCnt -= 8;
    }
}

/* DEFLATE 规定：霍夫曼码按“最高位先写”，其余数值（附加位）按低位先写。
   最初漏了这一步，Python 解压直接报错——补上翻转。 */
static unsigned dfl_rev(unsigned v, int n)
{
    unsigned r = 0;
    int i;
    for (i = 0; i < n; i++) r |= ((v >> i) & 1u) << (n - 1 - i);
    return r;
}

static void defl_huff(Defl *d, int sym)
{
    if (sym <= 143) defl_put(d, dfl_rev((unsigned)(0x30 + sym), 8), 8);
    else if (sym <= 255) defl_put(d, dfl_rev((unsigned)(0x190 + sym - 144), 9), 9);
    else if (sym <= 279) defl_put(d, dfl_rev((unsigned)(sym - 256), 7), 7);
    else defl_put(d, dfl_rev((unsigned)(0xC0 + sym - 280), 8), 8);
}

static void defl_dist_sym(Defl *d, int dsym)
{
    int r = 0, i;                       /* 距离码 5 位，MSB 在前 */
    for (i = 0; i < 5; i++) r |= ((dsym >> i) & 1) << (4 - i);
    defl_put(d, (unsigned)r, 5);
}

static const unsigned short dfl_lenBase[29] = { 3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258 };
static const unsigned char  dfl_lenExtra[29] = { 0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0 };
static const unsigned short dfl_distBase[30] = { 1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577 };
static const unsigned char  dfl_distExtra[30] = { 0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13 };

static int dfl_len_sym(int len, unsigned *extra, int *ebits)
{
    int i;
    for (i = 28; i >= 0; i--)
        if (len >= (int)dfl_lenBase[i]) {
            *extra = (unsigned)(len - dfl_lenBase[i]);
            *ebits = dfl_lenExtra[i];
            return 257 + i;
        }
    return 257;
}

static int dfl_dist_code(int dist, unsigned *extra, int *ebits)
{
    int i;
    for (i = 29; i >= 0; i--)
        if (dist >= (int)dfl_distBase[i]) {
            *extra = (unsigned)(dist - dfl_distBase[i]);
            *ebits = dfl_distExtra[i];
            return i;
        }
    return 0;
}

#define DFL_WSIZE 32768
#define DFL_HASH  16384

static BYTE *deflate_raw(const BYTE *in, size_t n, size_t *outLen)
{
    Defl d;
    int *head = NULL, *prev = NULL;
    size_t pos;
    d.cap = n + n / 2 + 128;
    d.out = (BYTE *)malloc(d.cap);
    if (!d.out) return NULL;
    d.len = 0; d.bitBuf = 0; d.bitCnt = 0;
    defl_put(&d, 1, 1);                       /* BFINAL */
    defl_put(&d, 1, 2);                       /* BTYPE=01 固定霍夫曼 */
    head = (int *)malloc(sizeof(int) * DFL_HASH);
    prev = (int *)malloc(sizeof(int) * (n ? n : 1));
    if (!head || !prev) { free(head); free(prev); free(d.out); return NULL; }
    { int i; for (i = 0; i < DFL_HASH; i++) head[i] = -1; }
    for (pos = 0; pos < n; ) {
        int best = 0, bestDist = 0;
        if (pos + 3 <= n) {
            unsigned h = (((unsigned)in[pos] << 10) ^ ((unsigned)in[pos + 1] << 5) ^ (unsigned)in[pos + 2]) & (DFL_HASH - 1);
            int cand = head[h], tries = 0;
            size_t maxLen = n - pos;
            if (maxLen > 258) maxLen = 258;
            while (cand >= 0 && tries < 96 && pos - (size_t)cand <= DFL_WSIZE) {
                size_t l = 0;
                while (l < maxLen && in[(size_t)cand + l] == in[pos + l]) l++;
                if ((int)l > best) {
                    best = (int)l; bestDist = (int)(pos - (size_t)cand);
                    if (best >= (int)maxLen) break;
                }
                cand = prev[cand];
                tries++;
            }
            prev[pos] = head[h];
            head[h] = (int)pos;
        }
        if (best >= 3) {
            unsigned ex = 0, dex = 0;
            int eb = 0, deb = 0;
            int sym = dfl_len_sym(best, &ex, &eb);
            int ds = dfl_dist_code(bestDist, &dex, &deb);
            int k;
            defl_huff(&d, sym);
            if (eb) defl_put(&d, ex, eb);
            defl_dist_sym(&d, ds);
            if (deb) defl_put(&d, dex, deb);
            for (k = 1; k < best && pos + (size_t)k + 3 <= n; k++) {
                size_t q = pos + (size_t)k;
                unsigned h2 = (((unsigned)in[q] << 10) ^ ((unsigned)in[q + 1] << 5) ^ (unsigned)in[q + 2]) & (DFL_HASH - 1);
                prev[q] = head[h2];
                head[h2] = (int)q;
            }
            pos += (size_t)best;
        } else {
            defl_huff(&d, in[pos]);
            pos++;
        }
    }
    defl_huff(&d, 256);
    if (d.bitCnt > 0) {
        if (d.len < d.cap) d.out[d.len] = (BYTE)(d.bitBuf & 0xFF);
        d.len++;
    }
    free(head); free(prev);
    if (d.len > d.cap) { free(d.out); return NULL; }   /* 不该发生，防御 */
    *outLen = d.len;
    return d.out;
}

static void zw16(HANDLE h, WORD v)
{
    DWORD w = 0;
    BYTE b[2];
    b[0] = (BYTE)(v & 0xFF);
    b[1] = (BYTE)(v >> 8);
    WriteFile(h, b, 2, &w, NULL);
}

static void zw32(HANDLE h, DWORD v)
{
    DWORD w = 0;
    BYTE b[4];
    b[0] = (BYTE)(v & 0xFF);
    b[1] = (BYTE)((v >> 8) & 0xFF);
    b[2] = (BYTE)((v >> 16) & 0xFF);
    b[3] = (BYTE)((v >> 24) & 0xFF);
    WriteFile(h, b, 4, &w, NULL);
}

typedef struct {
    char name[64];
    unsigned long crc, comp, uncomp, off;
    WORD tm, dt;
    WORD method;                        /* 0=存储 8=DEFLATE */
    BYTE *payload;                      /* 实际写入的数据 */
    int   ownPayload;                   /* 1=需 free */
} ZipEnt;

static void zip_dos_time(WORD *tm, WORD *dt)
{
    SYSTEMTIME st;
    GetLocalTime(&st);
    *tm = (WORD)((st.wHour << 11) | (st.wMinute << 5) | (st.wSecond / 2));
    *dt = (WORD)(((st.wYear - 1980) << 9) | (st.wMonth << 5) | st.wDay);
}

/* 把 path 加进 zip；不存在则跳过。返回是否加入 */
static BOOL zip_add(HANDLE hz, const TCHAR *dir, const TCHAR *file,
                    ZipEnt *ent, DWORD *nEnt, unsigned long *off)
{
    TCHAR full[MAX_PATH];
    HANDLE hf;
    DWORD size = 0, rd = 0;
    BYTE *buf;
    int i, n;
    if (*nEnt >= 16) return FALSE;
    XSNPRINTF(full, MAX_PATH, _T("%s%s"), dir, file);
    hf = CreateFile(full, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
                    FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) return FALSE;
    size = GetFileSize(hf, NULL);
    if (size == 0 || size > (16u << 20)) { CloseHandle(hf); return FALSE; }
    buf = (BYTE *)malloc(size);
    if (!buf) { CloseHandle(hf); return FALSE; }
    if (!ReadFile(hf, buf, size, &rd, NULL)) { free(buf); CloseHandle(hf); return FALSE; }
    CloseHandle(hf);

    {
        size_t clen = 0;
        BYTE *comp = deflate_raw(buf, rd, &clen);
        if (comp && clen < rd) {           /* 压得动就用 DEFLATE，否则回退存储 */
            ent[*nEnt].method = 8;
            ent[*nEnt].payload = comp;
            ent[*nEnt].comp = (unsigned long)clen;
            ent[*nEnt].ownPayload = 1;
        } else {
            free(comp);
            ent[*nEnt].method = 0;
            ent[*nEnt].payload = buf;      /* 直接用原缓冲，稍后统一释放 */
            ent[*nEnt].comp = rd;
            ent[*nEnt].ownPayload = 0;
        }
    }
    ent[*nEnt].off = *off;
    ent[*nEnt].crc = crc32_of(buf, rd);
    ent[*nEnt].uncomp = rd;
    /* 文件名：宽字符 -> ASCII（本工具生成的文件名都是 ASCII） */
    n = 0;
    for (i = 0; file[i] && n < 63; i++) {
        if (file[i] < 128) ent[*nEnt].name[n++] = (char)file[i];
        else ent[*nEnt].name[n++] = '_';
    }
    ent[*nEnt].name[n] = 0;
    zip_dos_time(&ent[*nEnt].tm, &ent[*nEnt].dt);

    zw32(hz, 0x04034b50UL);
    zw16(hz, 20);
    zw16(hz, 0);
    zw16(hz, ent[*nEnt].method);
    zw16(hz, ent[*nEnt].tm);
    zw16(hz, ent[*nEnt].dt);
    zw32(hz, (DWORD)ent[*nEnt].crc);
    zw32(hz, (DWORD)ent[*nEnt].comp);
    zw32(hz, rd);
    zw16(hz, (WORD)n);
    zw16(hz, 0);
    { DWORD w = 0; WriteFile(hz, ent[*nEnt].name, n, &w, NULL); }
    { DWORD w = 0; WriteFile(hz, ent[*nEnt].payload, (DWORD)ent[*nEnt].comp, &w, NULL); }
    if (ent[*nEnt].ownPayload) free(ent[*nEnt].payload);
    ent[*nEnt].payload = NULL;
    free(buf);
    *off += 30 + n + ent[*nEnt].comp;
    (*nEnt)++;
    return TRUE;
}

/* 生成 zip；成功返回路径 */
static BOOL export_zip(TCHAR *out, int cch)
{
    TCHAR dir[MAX_PATH], path[MAX_PATH], info[MAX_PATH];
    SYSTEMTIME st;
    HANDLE hz;
    ZipEnt ent[16];
    DWORD nEnt = 0, w = 0, cdOff;
    unsigned long off = 0, cdSize = 0;
    int i;
    TCHAR *slash;

    if (!GetModuleFileName(NULL, dir, MAX_PATH)) return FALSE;
    slash = _tcsrchr(dir, _T('\\'));
    if (slash) slash[1] = 0; else dir[0] = 0;

    GetLocalTime(&st);
    XSNPRINTF(path, MAX_PATH, _T("%sAutoTiming32_\u62a5\u544a_%04d%02d%02d_%02d%02d%02d.zip"),
              dir, st.wYear, st.wMonth, st.wDay, st.wHour, st.wMinute, st.wSecond);

    /* info.txt：本次读数摘要，便于对方不看报告也能懂 */
    XSNPRINTF(info, MAX_PATH, _T("%sinfo.txt"), dir);
    {
        HANDLE hi = CreateFile(info, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                               FILE_ATTRIBUTE_NORMAL, NULL);
        if (hi != INVALID_HANDLE_VALUE) {
            char txt[512];
            int n2 = _snprintf(txt, sizeof(txt),
                "Auto Timing 32 \u62a5\u544a\u6253\u5305\r\n"
                "\u751f\u6210\u65f6\u95f4: %04d-%02d-%02d %02d:%02d:%02d\r\n"
                "\u663e\u793a\u5668: %ls\r\n\u7ed3\u679c: \u9519\u8bef %d / \u8b66\u544a %d / \u63d0\u793a %d\r\n",
                st.wYear, st.wMonth, st.wDay, st.wHour, st.wMinute, st.wSecond,
                g_monitorName[0] ? g_monitorName : _T("-"),
                g_ep.nErr, g_ep.nWarn, g_ep.nInfo);
            if (n2 > 0) WriteFile(hi, txt, (DWORD)n2, &w, NULL);
            CloseHandle(hi);
        }
    }

    /* 打包前静默再生成一次全套（txt/html/EDID），保证 zip 里是最新且完整的 */
    g_quietExport = TRUE;
    export_report(NULL);
    export_html(NULL);
    export_edid(NULL);
    g_quietExport = FALSE;

    hz = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (hz == INVALID_HANDLE_VALUE) return FALSE;
    zip_add(hz, dir, _T("edid_report.txt"), ent, &nEnt, &off);
    zip_add(hz, dir, _T("edid_report.html"), ent, &nEnt, &off);
    zip_add(hz, dir, _T("monitor_edid.bin"), ent, &nEnt, &off);
    zip_add(hz, dir, _T("edid_diag.txt"), ent, &nEnt, &off);
    zip_add(hz, dir, _T("edid_baseline.bin"), ent, &nEnt, &off);
    zip_add(hz, dir, _T("rules.json"), ent, &nEnt, &off);
    zip_add(hz, dir, _T("info.txt"), ent, &nEnt, &off);

    cdOff = off;
    for (i = 0; i < (int)nEnt; i++) {
        int n = (int)strlen(ent[i].name);
        zw32(hz, 0x02014b50UL);
        zw16(hz, 20); zw16(hz, 20);
        zw16(hz, 0); zw16(hz, ent[i].method);
        zw16(hz, ent[i].tm); zw16(hz, ent[i].dt);
        zw32(hz, (DWORD)ent[i].crc);
        zw32(hz, (DWORD)ent[i].comp);
        zw32(hz, (DWORD)ent[i].uncomp);
        zw16(hz, (WORD)n); zw16(hz, 0); zw16(hz, 0);
        zw16(hz, 0); zw16(hz, 0);
        zw32(hz, 0);
        zw32(hz, ent[i].off);
        { DWORD ww = 0; WriteFile(hz, ent[i].name, n, &ww, NULL); }
        cdSize += 46 + n;
    }
    zw32(hz, 0x06054b50UL);
    zw16(hz, 0); zw16(hz, 0);
    zw16(hz, (WORD)nEnt); zw16(hz, (WORD)nEnt);
    zw32(hz, cdSize);
    zw32(hz, cdOff);
    zw16(hz, 0);
    CloseHandle(hz);
    DeleteFile(info);
    if (out && cch > 0) _tcsncpy(out, path, cch - 1), out[cch - 1] = 0;
    return nEnt > 0;
}

static void export_report(HWND hwnd)
{
    TCHAR path[MAX_PATH]; HANDLE hf; DWORD written = 0;
    const BYTE bom[2] = { 0xFF, 0xFE };

    if (g_reportLen <= 0) edid_check();
    if (GetModuleFileName(NULL, path, MAX_PATH)) {
        TCHAR *slash = _tcsrchr(path, _T('\\'));
        if (slash) _tcscpy(slash + 1, _T("edid_report.txt"));
        else _tcscpy(path, _T("edid_report.txt"));
    } else {
        if (!GetTempPath(MAX_PATH, path)) return;
        _tcscpy(path, _T("edid_report.txt"));
    }
    hf = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                    FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) {
        if (!GetTempPath(MAX_PATH, path)) return;
        _tcscat(path, _T("edid_report.txt"));
        hf = CreateFile(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                        FILE_ATTRIBUTE_NORMAL, NULL);
        if (hf == INVALID_HANDLE_VALUE) {
            if (!g_quietExport) MessageBox(hwnd, _T("无法写入报告文件。"), _T("导出报告"),
                       MB_OK | MB_ICONWARNING);
            return;
        }
    }
    /* 报告用 UTF-8（带 BOM）写出：记事本、PowerShell、cmd、Python、Excel 都能直接读 */
    {
        int u8n = WideCharToMultiByte(CP_UTF8, 0, g_report, -1, NULL, 0, NULL, NULL);
        char *u8 = (u8n > 0) ? (char *)malloc((size_t)u8n + 1) : NULL;
        if (u8) {
            const unsigned char u8bom[3] = { 0xEF, 0xBB, 0xBF };
            WideCharToMultiByte(CP_UTF8, 0, g_report, -1, u8, u8n, NULL, NULL);
            WriteFile(hf, u8bom, 3, &written, NULL);
            WriteFile(hf, u8, (DWORD)(u8n - 1), &written, NULL);
            free(u8);
        } else {
            WriteFile(hf, bom, 2, &written, NULL);
            WriteFile(hf, g_report, (DWORD)(_tcslen(g_report) * sizeof(TCHAR)), &written, NULL);
        }
    }
    CloseHandle(hf);
    {
        TCHAR msg[600];
        XSNPRINTF(msg, sizeof(msg) / sizeof(TCHAR),
                  _T("检查报告已导出到：\n\n%s"), path);
        if (!g_quietExport) MessageBox(hwnd, msg, _T("导出报告"), MB_OK | MB_ICONINFORMATION);
    }
}

/* ==================================================================== */
/*  列表 / 状态栏刷新                                                    */
/* ==================================================================== */

/* 每行内容的“指纹”：只有真正变了才重写单元格。
   切一次模式，24 行里通常只有 2 行内容变了；以前每次都把 24 行 × 4 列全写一遍，
   列表一直在重绘，叠加静态文本刷新就是成片的闪烁。 */
static DWORD g_rowSig[MAX_MODES];
static BOOL  g_rowSigValid = FALSE;

static void row_sig_reset(void)
{
    int i;
    for (i = 0; i < MAX_MODES; i++) g_rowSig[i] = 0xFFFFFFFFu;
    g_rowSigValid = TRUE;
}

static const TCHAR *cds_reason_short(LONG r);   /* 定义在后面（apply_mode 之前） */

/* 用界面字体量一段文字的实际像素宽度（和 ListView 内部排版同一套 GDI 度量）。
   用途：备注列拼接前先算宽度，宁可少显示一段，也绝不让 ListView 打省略号。 */
static int ui_text_px(const TCHAR *s)
{
    HDC dc;
    HFONT old = NULL;
    SIZE sz;
    int w = 0;
    if (!s || !s[0]) return 0;
    dc = GetDC(g_list ? g_list : g_mainWnd);
    if (!dc) return 0;
    if (g_uiFont) old = (HFONT)SelectObject(dc, g_uiFont);
    if (GetTextExtentPoint32(dc, s, (int)_tcslen(s), &sz)) w = sz.cx;
    if (old) SelectObject(dc, old);
    ReleaseDC(g_list ? g_list : g_mainWnd, dc);
    return w;
}

/* 备注列“文字可用宽度” = 列宽 − 左右单元格留白（ListView 每格左右各约 6px）。
   列宽每次布局都可能变（DPI/窗口尺寸），所以每次都现算。 */
static int note_budget_px(void)
{
    int cw;
    if (!g_list) return PX(200);
    cw = ListView_GetColumnWidth(g_list, 3);
    if (cw <= 0) cw = PX(233);
    return cw - PX(12);
}

static void refresh_list_text(void)
{
    int i, changed = 0, chgFirst = -1, chgLast = -1;
    if (!g_list) return;
    if (!g_rowSigValid) row_sig_reset();

    SendMessage(g_list, WM_SETREDRAW, FALSE, 0);      /* 整批改完只重画一次 */
    for (i = 0; i < g_nmodes; i++) {
        TCHAR buf[96], hit[24], note[96];
        DWORD n = hit_count_mode(i);
        const TCHAR *cov;
        int isCur = mode_is_current(i) ? 1 : 0;
        int isChk = row_checked(i) ? 1 : 0;
        int edidMiss = (edid_source(g_modes[i].w, g_modes[i].h, g_modes[i].freq) == 0);
        int failed = (hit_fail_mode(i) > 0);
        int frozen = (g_looping && g_freezeCounters) ? 1 : 0;
        /* 备注列显示的是「链路编码 + 位深 + HDR」，这三样以前不在指纹里：
           于是颜色格式从 RGB 切到 YCbCr444、或位深从 8bit 变 10bit 时，
           只要“哪一行是当前模式”没变，sig 就一样，这一行被跳过不重绘，
           备注列就一直停在旧值（用户看到的现象就是“明明 YCbCr444 却显示 RGB”）。 */
        DWORD fmtSig = (DWORD)((isCur && !frozen)
                               ? (((unsigned)g_fmtEnc + 1) & 0x7u)
                                 | (((unsigned)g_fmtBpc & 0xFu) << 3)
                                 | (((unsigned)(g_fmtHdr + 1) & 0x3u) << 7)
                               : 0u);
        DWORD effSig = 0;
        {
            HitRec *hr0 = hit_of(i, FALSE);
            if (hr0 && hr0->tried) {
                /* 位 0-6：实际生效的宽高刷新率
                   位 7：这一行是否已经试过（决定“切换”列有没有内容） */
                effSig = (((hr0->aw >> 3) ^ (hr0->ah << 1) ^ (hr0->af << 6)) & 0x7Fu);
                effSig |= 0x80u;
            }
        }
        DWORD sig = (frozen ? 0u : (n & 0x3FFu)) | ((DWORD)isCur << 10)
                  /* 位 11-12 原为“覆盖标记”，该列已改成纯次数，不再参与指纹 */
                  | ((DWORD)edidMiss << 13) | ((DWORD)failed << 14)
                  | ((DWORD)isChk << 15)
                  | (fmtSig << 16)
                  | ((effSig & 0x7Fu) << 25);   /* 位 25-31：实际生效值变了也要重绘 */

        if (sig == g_rowSig[i]) continue;  /* 没变，跳过 */
        g_rowSig[i] = sig;
        changed = 1;
        if (chgFirst < 0) chgFirst = i;
        chgLast = i;

        XSNPRINTF(buf, sizeof(buf) / sizeof(TCHAR),
                  _T("%s%lu\u00d7%lu@%luHz"),
                  isCur ? _T("\u25b6 ") : _T("   "),
                  (unsigned long)g_modes[i].w,
                  (unsigned long)g_modes[i].h,
                  (unsigned long)g_modes[i].freq);
        ListView_SetItemText(g_list, i, 0, buf);

        /* 「切换」列 = 纯次数，不做任何标记后缀。
           以前这里会拼 “12✔”（已覆盖）/“12…”（切过但本轮没走完）——
           符号挤在数字后面既看不清，又会被列宽裁成省略号。
           覆盖情况在底部状态行的「覆盖 x/y」里已经有了，这一列只报数。 */
        if (n) XSNPRINTF(hit, sizeof(hit) / sizeof(TCHAR), _T("%lu"),
                         (unsigned long)n);
        else   _tcscpy(hit, _T("—"));
        (void)cov;
        if (!frozen)        /* 冻结计数：这一列保持不动 */
            ListView_SetItemText(g_list, i, 2, hit);

        /* ---- 「备注」列：一行说完这一条模式的全部情况 ----
           以前“实际生效”单独占一列 104px，可绝大多数行是空的（只有回读不一致
           才写值），白占宽度，还把「时序」「备注」挤出了省略号。现在并进备注，
           按固定顺序拼：实际生效 → 链路(YCbCr444 8bit·HDR) → ⚠EDID未声明 → ✘失败原因。
           拼完实测像素宽度，一旦超过列宽就按优先级丢低优先级片段
           （链路 < ⚠EDID < 失败原因 < 实际生效），保证永远不出现省略号。 */
        {
            TCHAR seg[4][32];
            int  pri[4];
            HitRec *hr = hit_of(i, FALSE);
            const TCHAR *why = NULL;

            seg[0][0] = seg[1][0] = seg[2][0] = seg[3][0] = 0;
            /* 1) 实际生效（最高优先级） */
            if (hr && hr->tried && hr->aw && hr->ah
                && !(hr->aw == g_modes[i].w && hr->ah == g_modes[i].h
                     && hr->af == g_modes[i].freq)) {
                XSNPRINTF(seg[0], sizeof(seg[0]) / sizeof(TCHAR),
                          _T("→%lu×%lu@%luHz"),
                          (unsigned long)hr->aw, (unsigned long)hr->ah,
                          (unsigned long)hr->af);
                pri[0] = 0;
            }
            /* 2) 当前模式的链路信息。位深写成 “8bit / 10bit”（用户要求：
                  以前写 “8b” 容易被误读成“带宽/8bit 面板”之类）。
                  HDR 只按真实状态标：advancedColorEnabled 为真才写 “·HDR”，
                  绝不因为“位深是 10bit”就推断成 HDR —— 10bit 与 HDR 是两件事，
                  SDR 桌面同样可以跑 10bit。 */
            if (isCur) {
                /* 写全称 YCbCr444 / YCbCr422 / YCbCr420。
                   以前只写 “444”“422”“420”，前面没有 YCbCr —— 一眼看过去不知道
                   是哪种颜色编码，甚至会被当成“4:4:4 采样”之类的采样格式。 */
                const TCHAR *enc = (g_fmtEnc == 1) ? _T("YCbCr444")
                                 : (g_fmtEnc == 2) ? _T("YCbCr422")
                                 : (g_fmtEnc == 3) ? _T("YCbCr420") : _T("RGB");
                int bpc = g_fmtBpc ? g_fmtBpc : 8;
                int showHdr = (g_fmtHdr == 1) ? 1 : 0;
                XSNPRINTF(seg[1], sizeof(seg[1]) / sizeof(TCHAR),
                          showHdr ? _T("%s %dbit·HDR") : _T("%s %dbit"),
                          enc, bpc);
                pri[1] = 3;
            }
            /* 3) EDID 未声明 */
            if (edidMiss) {
                _tcscpy(seg[2], _T("⚠EDID未声明"));
                pri[2] = 2;
            }
            /* 4) 失败原因（含“位深未达标”） */
            if (failed) {
                if (hr) {
                    if (hr->res == APPLY_MISMATCH) why = _T("✘未到位");
                    else if (hr->res == APPLY_REJECT && hr->code)
                        why = cds_reason_short(hr->code);
                }
                _tcscpy(seg[3], why ? why : _T("✘切换失败"));
                pri[3] = 1;
            }

            {
                /* 先全放；放不下就把“优先级最低”的那一段丢掉再试：
                   keepLv=3 全放 → 2 丢链路 → 1 再丢⚠EDID → 0 只留“实际生效”。
                   这样永远能收在列宽内，不会让 ListView 自己打省略号。 */
                int keepLv, budget = note_budget_px();
                for (keepLv = 3; keepLv >= 0; keepLv--) {
                    int k, first = 1;
                    note[0] = 0;
                    for (k = 0; k < 4; k++) {
                        if (!seg[k][0]) continue;
                        if (pri[k] > keepLv) continue;
                        if (!first) _tcscat(note, _T("·"));
                        _tcscat(note, seg[k]);
                        first = 0;
                    }
                    if (keepLv == 0) break;                  /* 只剩最高优先级了 */
                    if (ui_text_px(note) <= budget) break;
                }
            }
        }
        ListView_SetItemText(g_list, i, 3, note);
    }
    SendMessage(g_list, WM_SETREDRAW, TRUE, 0);
    /* 只让“真正变了的那几行”重绘，不要整片 InvalidateRect：
       1Hz 状态刷新时整片重绘会让整块列表每秒闪一次，
       高速相机拍照采集时尤其明显。 */
    if (changed) {
        ListView_RedrawItems(g_list, chgFirst, chgLast);
        UpdateWindow(g_list);
    }
}

/* 更新“全选/清空”按钮文字：全部已勾选则显示“清空”，否则“全选” */
static void update_select_all_button(void)
{
    int n = ListView_GetItemCount(g_list), k, all = (n > 0);
    for (k = 0; k < n; k++) {
        if (!row_checked(k)) { all = 0; break; }
    }
    if (g_btnAll)
        set_text_changed(g_btnAll, all ? _T("清空勾选(&A)") : _T("全选(&A)"));
}

/* 只有文本真的变了才 SetWindowText。
   静态文本控件每次设文本都会“先擦背景再画字”，每秒刷新/每次切模式都刷一遍，
   肉眼就是字体闪一下；内容没变时直接跳过，能省掉绝大部分重绘。 */
static void set_text_changed(HWND h, const TCHAR *s)
{
    TCHAR cur[512];
    if (!h || !s) return;
    if (GetWindowText(h, cur, (int)(sizeof(cur) / sizeof(TCHAR))) > 0 &&
        _tcscmp(cur, s) == 0)
        return;
    SetWindowText(h, s);
}

/* rect of status line i (follows layout DPI) */
/* 状态行行高：按实际字体度量算，避免小 DPI 下三条挤在一起、最后一条被裁 */
static int status_line_h(void)
{
    HDC dc;
    HGDIOBJ old;
    TEXTMETRIC tm;
    int h = PX(16);
    if (!g_mainWnd) return h;
    dc = GetDC(g_mainWnd);
    if (!dc) return h;
    old = SelectObject(dc, g_uiFont);
    if (GetTextMetrics(dc, &tm)) h = tm.tmHeight + PX(3);
    SelectObject(dc, old);
    ReleaseDC(g_mainWnd, dc);
    if (h < PX(14)) h = PX(14);
    return h;
}

/* 状态区总高度（三条 + 上下留白） */
static int status_band_h(void)
{
    return status_line_h() * STATUS_LINES + PX(8);
}

static void status_line_rect(int i, RECT *r)
{
    RECT cr; int cw = 0, ch = 0;
    if (g_mainWnd && GetClientRect(g_mainWnd, &cr)) { cw = cr.right - cr.left; ch = cr.bottom - cr.top; }
    if (cw <= 0) cw = PX(600);
    if (ch <= 0) ch = PX(396);
    {
        int lh = status_line_h();
        int band = lh * STATUS_LINES + PX(8);
        r->left   = PX(12);
        r->right  = cw - PX(12);              /* 宽度跟着窗口走 */
        r->top    = ch - band + PX(4) + i * lh;
        r->bottom = r->top + lh - PX(2);
    }
}

/* update one status line: skip when unchanged; else invalidate only that strip.
   Background is painted by WM_PAINT -> no erase-then-draw flash. */
static void set_status_line(int i, const TCHAR *txt)
{
    RECT r;
    if (i < 0 || i >= STATUS_LINES) return;
    if (!txt) txt = _T("");
    if (_tcscmp(g_statusText[i], txt) == 0) return;
    _tcsncpy(g_statusText[i], txt, STATUS_CCH - 1);
    g_statusText[i][STATUS_CCH - 1] = 0;
    status_line_rect(i, &r);
    if (g_mainWnd) InvalidateRect(g_mainWnd, &r, FALSE);
}

/* draw the 3 status lines inside the main window WM_PAINT */
/* 当前模式在列表里的下标（带 300ms 缓存）。
   列表斑马纹/高亮每帧都要问一次“这行是不是当前行”，
   不能每行都去 EnumDisplaySettings 一遍。 */
static int list_current_index(void)
{
    DWORD now = GetTickCount();
    if (now - g_curIdxTick < 300 && g_curIdxTick) return g_curIdx;
    g_curIdxTick = now;
    g_curIdx = -1;
    if (g_nmodes > 0) {
        int i;
        for (i = 0; i < g_nmodes; i++) {
            if (mode_is_current(i)) { g_curIdx = i; break; }
        }
    }
    return g_curIdx;
}

/* 列表行配色：斑马纹 + 当前行浅蓝。
   只改颜色（NM_CUSTOMDRAW 的 CDRF_NEWFONT），不接管绘制，
   所以不会像 v8.x 那样因为自绘把勾选框/滚动条画坏。 */
static LRESULT list_custom_draw(LPNMLVCUSTOMDRAW cd)
{
    switch (cd->nmcd.dwDrawStage) {
    case CDDS_PREPAINT:
        return CDRF_NOTIFYITEMDRAW;
    case CDDS_ITEMPREPAINT: {
        int i = (int)cd->nmcd.dwItemSpec;
        int cur = list_current_index();
        /* 选中行必须交回系统画：一旦我们设了 clrTextBk，系统就不再用选中色，
           整行蓝底会消失（看起来像“点了没反应”）。热跟踪同理。 */
        if (cd->nmcd.uItemState & (CDIS_SELECTED | CDIS_HOT | CDIS_FOCUS))
            return CDRF_DODEFAULT;
        if (i == cur) {
            cd->clrTextBk = UI_ROW_CUR;
            cd->clrText   = UI_TEXT;
        } else if (i & 1) {
            cd->clrTextBk = UI_ROW_ALT;
            cd->clrText   = UI_TEXT;
        } else {
            cd->clrTextBk = RGB(255, 255, 255);
            cd->clrText   = UI_TEXT;
        }
        return CDRF_NEWFONT;
    }
    }
    return CDRF_DODEFAULT;
}

static void paint_status_lines(HDC dc)
{
    int i; HFONT old;
    RECT cr;
    /* 状态区上方一条 1px 分隔线：把“操作区”和“状态区”视觉上分开，
       比原来只有一片空白更像一个独立的信息栏。 */
    if (g_mainWnd && GetClientRect(g_mainWnd, &cr)) {
        int y = cr.bottom - status_band_h();
        th_hline(dc, PX(10), cr.right - PX(10), y, UI_LINE);
    }
    old = (HFONT)SelectObject(dc, g_uiFont);
    SetBkMode(dc, TRANSPARENT);
    /* 三行状态用次级灰，比正文轻一点，像一条安静的状态栏 */
    SetTextColor(dc, UI_TEXT_DIM);
    for (i = 0; i < STATUS_LINES; i++) {
        RECT r;
        if (!g_statusText[i][0]) continue;
        status_line_rect(i, &r);
        DrawText(dc, g_statusText[i], -1, &r,
                 DT_LEFT | DT_SINGLELINE | DT_VCENTER | DT_NOPREFIX | DT_END_ELLIPSIS);
    }
    if (old) SelectObject(dc, old);
}


static void fill_list(void);      /* update_status 里的列表自愈要用 */
static void sync_hdr_button(void);   /* update_status 里要同步按钮文字 */

static void update_status(void)
{
    fmt_refresh_from_dc();     /* 链路可能被驱动/系统重新协商，1Hz 刷新即可 */
    sync_hdr_button();
    /* 备注列（编码/位深/HDR）也必须在 1Hz 刷新里跟一次：
       以前这里只刷状态栏和按钮，列表的备注列只在“换模式/读EDID”时才重画，
       于是用户在显卡驱动面板把 RGB 改成 YCbCr444 后，备注列会一直停在 RGB。
       refresh_list_text 内部有行指纹，未变化的行不会重绘，不会引入闪烁。 */
    if (g_list && !g_looping) refresh_list_text();
    TCHAR info[340], cur[240], st[300];
    /* 自愈：显示模式列表被清空（例如切分辨率瞬间枚举到 0 个模式）时补填回来 */
    if (g_list && g_allCount > 0 && g_nmodes > 0 && ListView_GetItemCount(g_list) == 0) {
        fill_list();
    }
    DEVMODEA dm; DWORD cw, ch, cf, cb;
    BOOL okCur = FALSE;

    ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
    if (EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &dm)) {
        okCur = TRUE;
        cw = dm.dmPelsWidth; ch = dm.dmPelsHeight;
        cf = dm.dmDisplayFrequency; cb = dm.dmBitsPerPel;
    } else {
        cw = g_origW; ch = g_origH; cf = g_origFreq; cb = g_origBpp;
    }

    /* 第一行：总体信息 */
    if (g_looping) {
        XSNPRINTF(info, sizeof(info) / sizeof(TCHAR),
            _T("循环中 \u00b7 策略: %s \u00b7 间隔 %d 秒 \u00b7 显示器: %s \u00b7 目标 %d 组%s"),
            strat_name(g_strategy), g_timerSec,
            g_monitorName[0] ? g_monitorName : _T("(未知)"), g_loopCount,
            /* 用户按 ESC/单击关掉了画面：这条提示必须常驻，否则会被每秒的状态刷新冲掉 */
            g_patClosedByUser
                ? _T(" \u00b7 \u6d4b\u8bd5\u753b\u9762\u5df2\u5173\u95ed\uff08\u518d\u6309 ESC \u6216\u70b9\u201c\u505c\u6b62\u5e76\u6062\u590d\u201d\u7ed3\u675f\uff09")
                : _T(""));
    } else if (g_edidOk && g_monitorName[0]) {
        if (g_edidEmpty)
            XSNPRINTF(info, sizeof(info) / sizeof(TCHAR),
                _T("显示器: %s | EDID 声明 %d 个模式，但系统未提供其中任何模式，已显示全部"),
                g_monitorName, g_edidCount);
        else
            XSNPRINTF(info, sizeof(info) / sizeof(TCHAR),
                _T("显示器: %s | EDID 声明 %d 个模式 | 列表 %d 个（%s）"),
                g_monitorName, g_edidCount, g_nmodes,
                g_edidFilter
                    ? _T("仅 32 位 + EDID 过滤") : _T("仅 32 位"));
    } else if (g_hasOrig) {
        XSNPRINTF(info, sizeof(info) / sizeof(TCHAR),
            _T("未读到 EDID（%s），显示系统全部 32 位模式"), g_edidDiag);
    } else {
        XSNPRINTF(info, sizeof(info) / sizeof(TCHAR),
            _T("共 %d 个模式（仅 32 位，已去重）"), g_nmodes);
    }
    set_status_line(0, info);

    /* 第二行：当前模式 + 活动信号 */
    {
        DWORD aw, ah, ar; double pclk;
        if (!okCur) {
            /* 连当前模式都读不到：保持上一次的文字，不要写出不一样的内容 */
        } else if (get_active_signal(&aw, &ah, &ar, &pclk, NULL)) {
            XSNPRINTF(cur, sizeof(cur) / sizeof(TCHAR),
                      _T("当前 %lu×%lu @ %luHz (%lu位)  |  活动信号 %lu×%lu @ %luHz, %.0f MHz%s"),
                      (unsigned long)cw, (unsigned long)ch, (unsigned long)cf, (unsigned long)cb,
                      (unsigned long)aw, (unsigned long)ah, (unsigned long)ar, pclk,
                      (aw == cw && ah == ch) ? _T("") : _T("  [与桌面不同]"));
            set_status_line(1, cur);
        } else if (!g_statusText[1][0]) {
            /* 只有第一次就读不到时才写兜底文字；之后保持上一次的，
               否则“偶发读失败”会让文字变化，相机比对就会误报 */
            XSNPRINTF(cur, sizeof(cur) / sizeof(TCHAR),
                      _T("当前 %lu×%lu @ %luHz (%lu位)  |  活动信号: 无法读取"),
                      (unsigned long)cw, (unsigned long)ch, (unsigned long)cf, (unsigned long)cb);
            set_status_line(1, cur);
        }
    }

    /* 第三行：统计 + 覆盖率 + 测试画面状态 */
    {
        /* 用时里扣掉“暂停”累计时长；暂停期间定格不动 */
        DWORD el = g_statElapsed;
        if (g_looping) {
            DWORD now = g_paused ? g_pauseStart : GetTickCount();
            DWORD used = now - g_statStartTick;
            if (used > g_pauseAccum) used -= g_pauseAccum; else used = 0;
            el = used / 1000;
        }
        int cov = 0, tot = 0;
        TCHAR patbuf[96];
        const TCHAR *pat = g_patMode == PAT_OFF ? _T("关") :
                           g_patMode == PAT_SOLID ? _T("纯色") :
                           g_patMode == PAT_GRAY ? _T("灰阶") :
                           g_patMode == PAT_CHECKER ? _T("棋盘格") :
    g_patMode == PAT_CHECKER1 ? _T("单像素棋盘") :
    g_patMode == PAT_FINETEX ? _T("细纹渐变") : _T("综合");
        coverage_stats(&cov, &tot);
        /* \u9009\u4e86\u7c7b\u578b\u4f46\u8fd8\u6ca1\u5f00\u59cb\u5faa\u73af\uff1a\u5982\u5b9e\u6807\u6ce8\u201c\u5f00\u59cb\u5faa\u73af\u540e\u663e\u793a\u201d */
        if (g_patMode != PAT_OFF && !g_looping && !g_patVisible) {
            XSNPRINTF(patbuf, sizeof(patbuf) / sizeof(TCHAR),
                      _T("%s\uFF08\u5f00\u59cb\u5faa\u73af\u540e\u663e\u793a\uFF09"), pat);
            pat = patbuf;
        }
        XSNPRINTF(st, sizeof(st) / sizeof(TCHAR),
            _T("统计: 完整循环 %lu 次 | 累计切换 %lu 次 | 失败 %lu 次 | 用时 %02lu:%02lu:%02lu | 覆盖 %d/%d | 测试画面: %s"),
            (unsigned long)g_statCycles, (unsigned long)g_statSwitches,
            (unsigned long)g_statFail,
            (unsigned long)(el / 3600), (unsigned long)((el % 3600) / 60),
            (unsigned long)(el % 60), cov, tot, pat);
        /* 冻结计数：跑循环时第三行（循环次数/累计切换/用时）保持循环开始时的样子，
           拍照比对就不会因为数字轮换而 NG。第二行“当前 分辨率@刷新率”仍然实时更新。 */
        if (!(g_looping && g_freezeCounters))
            set_status_line(2, st);
    }
}

/* “说明”选项卡正文 */
static const TCHAR *g_helpText =
    _T("【循环策略】\r\n")
    _T("  · 顺序：按列表顺序 1,2,3…循环，最稳妥，保证每组都切到。\r\n")
    _T("  · 随机打乱：每轮把勾选的模式重新打乱后依次切换，避免固定顺序造成的心理预期。\r\n")
    _T("  · 往返 ping-pong：1,2,3,…,n,n-1,…,2,1 来回切换，端点不重复，适合观察相邻两组来回切。\r\n")
    _T("  · 极限高刷重点轰炸：把刷新率最高的前 25%（至少 1 组、最多 8 组）作为重点，\r\n")
    _T("    约 80% 的切换落在重点组上，其余 20% 轮流覆盖其它组，专门压高刷时序。\r\n")
    _T("  · “完整循环”计数：顺序/随机/往返按计划序列走完一轮算一次；\r\n")
    _T("    高刷重点轰炸按“所有勾选组都至少切到一次”算一次。\r\n")
    _T("\r\n【覆盖率】\r\n")
    _T("  列表第 4 列是“本轮切换次数”，第 5 列 ✔ 表示已覆盖、… 表示还没轮到。\r\n")
    _T("  列表下方实时显示“覆盖率 x/y”和未覆盖的组，确保没有遗漏。\r\n")
    _T("  每次点“开始循环”会清零统计；也可随时点“重置统计”手动清零。\r\n")
    _T("\r\n【全屏测试画面】\r\n")
    _T("  默认关闭。选好类型后不会立即弹画面，点“开始循环”后才随切换一起显示；\r\n")
    _T("  循环过程中改类型会立即生效；单击列表手动切换时也会跟随显示。\r\n")
    _T("  每切换一组 timing 会自动全屏显示测试画面（下拉框可选）：\r\n")
    _T("  · 纯色循环：红→绿→蓝→白→黑，可看偏色、坏点、闪烁；\r\n")
    _T("  · 灰阶：上段 0-255 平滑渐变、中段 16 级阶梯、下段 0-15 黑阶，看层次与黑位压缩；\r\n")
    _T("  · 棋盘格：四个象限分别是 1/2/8/32 像素方格，1 像素格可判断是否被缩放/模糊；\r\n")
    _T("  · 综合循环：以上依次循环。\r\n")
    _T("  一组 timing 的停留时间内会按顺序放完该类型的全部画面；\r\n")
    _T("  画面左上角显示当前时序信息（约 2.5 秒后自动隐藏，避免遮挡）。\r\n")
    _T("  关闭方式：单击测试画面、按 ESC、或点“停止并恢复”。\r\n")
    _T("  ESC 是两段式的：第一次关掉画面（循环继续），画面已关时再按一次直接停止循环并恢复；\r\n")
    _T("  状态行会常驻提示“测试画面已关闭”，不会被刷新冲掉。\r\n")
    _T("\r\n【模式列表与恢复】\r\n")
    _T("  · 同一分辨率的 119/120、59/60 这类“只差 1Hz”的重复枚举（Windows 会把同一时序报两次）\r\n")
    _T("    已合并为一行，保留较高刷新率，避免循环计划里出现重复时序、覆盖率统计虚高。\r\n")
    _T("  · “停止并恢复”会精确回到开始循环前的模式；若驱动期间改动了系统默认显示模式，\r\n")
    _T("    也会一并还原，做到不留痕迹。循环中直接关窗口同样会先恢复再退出。\r\n")
    _T("  · 双击列表某一行＝手动切到该模式（会写入注册表，关机重启仍生效）。\r\n")
    _T("【EDID 校验（重点）】\r\n")
    _T("  切到“EDID 检查”选项卡，点“重新校验”即可得到按严重级别归类的报告：\r\n")
    _T("  错误（不合格）/ 警告（风险与一致性）/ 提示，每条都带规则编号与位置。\r\n")
    _T("  规则覆盖：\r\n")
    _T("   · 结构：块头、逐块校验和、扩展块数量与实到是否相符、CTA/DisplayID 结构；\r\n")
    _T("   · 时序：DTD 合法性、重复声明、标准时序编码、首选项与首描述符一致性；\r\n")
    _T("   · 一致性：DTD 像素时钟/行频/刷新率是否超出 0xFD 范围限制声明（EDID-022，\r\n")
    _T("     高刷点不亮的头号原因）、VRR 上限与范围上限、DSC 与 Max_FRL_Rate 配合；\r\n")
    _T("   · 能力：CTA VIC、音频标志与音频块、HDMI VSDB / HDMI Forum / FreeSync /\r\n")
    _T("     HDR 静态元数据、DisplayID 子块；链路带宽与最高时序是否匹配（EDID-045）。\r\n")
    _T("  高刷面板的 VRR 区间：0xFD 与 AMD 8 位字段都是单字节上限（≤255），540Hz 这类面板只能用\r\n")
    _T("  厂商私有区（16 位小端）表达真正的上限。本版会合并所有来源、取最宽值给出“有效 VRR 区间”，\r\n")
    _T("  并列出每个来源（如 28-540 Hz ← 0xFD 48-255 · AMD 8 位 48-240 · 私有区 28/540）。\r\n")
    _T("  同时会解析 DisplayID Type I 时序，因此 540Hz 这类只写在 DisplayID 里的时序也会进时序表。\r\n")
    _T("  读取可靠性：报告会列出本次 EDID 的每一路来源（注册表直读 / SetupAPI / WMI）\r\n")
    _T("  并核对基础块是否一致（EDID-051），同时用 GPU 上报的 EDID 标识核对是否读错\r\n")
    _T("  显示器（EDID-052）。\r\n")
    _T("  读错显示器时怎么办：报告表头或状态栏出现“⚠ 与链路上报不一致”就说明读到的不是所选\r\n")
    _T("  显示器的 EDID（注册表里常残留换掉过的显示器记录）。本版会先解析所选显示器的枚举实例\r\n")
    _T("  并按“实例匹配 > 链路标识/名称一致 > 含扩展块更长”挑 EDID，仍不一致时请用\r\n")
    _T("  AutoTiming32.exe --diag-edid 生成 edid_diag.txt（含每个候选的得分）交工程师排查。\r\n")
    _T("  固件回归：点“存为基线”保存当前 EDID；改完固件再点“对比基线”，\r\n")
    _T("  会列出字段、范围限制、时序、VIC、VRR/HDR/DSC 能力的所有差异。\r\n")
    _T("  公司规则文件：把规则写进程序目录的 rules.json（或用 --rules 指定）即可按公司口径判定：\r\n")
    _T("  厂商代码(046)、型号名正则(047)、面板尺寸(048/049)、最高刷新率(050/070)、VRR 上限(043)、\r\n")
    _T("  必备能力 HDR(039)/DSC(040)/VRR(041)、要求 DisplayID Type I 时序(071)。不放该文件则行为不变，\r\n")
    _T("  参考程序目录里的 rules.example.json。正则只支持 ^ $ .* 与字面量（不区分大小写）。\r\n")
    _T("  链路与带宽：报告会给出 链路接口（HDMI/DVI/DP，链路上报 + EDID 声明）、活动信号像素率、\r\n")
    _T("  当前与最高时序的带宽需求（8/10bpc）、链路预算（HDMI 取 VSDB/FRL 声明；DP 在 DPCD 读不到，\r\n")
    _T("  给参考值），以及 DSC 声明与“按带宽推断是否必须依赖 DSC”。注意：USB-C/DP Alt Mode 与原生 DP\r\n")
    _T("  在 Windows 显示 API 下同为 DisplayPort，无法区分；DP 的 DSC 能力也不写在 EDID 里。\r\n")
    _T("  链路实测：NVIDIA 显卡经 NVAPI 直接读出当前 DP 链路速率与 lane 数（如 HBR3 × 4 lane = 25.92Gbps），\r\n")
    _T("  据此可给出“必然启用 DSC / 不需要 DSC”的确定判断；没有厂商 SDK 时只给参考预算与推断。\r\n")
    _T("  热插拔：换显示器/改接线后会自动重读（防抖 1.5 秒），循环过程中不打断。\r\n")
    _T("  报告打包：点“导出报告”会重新生成 txt/html/EDID 二进制后一起打进 AutoTiming32_报告_日期时间.zip\r\n")
    _T("  （DEFLATE 压缩，报告文本约省 45%），直接发这个 zip 即可。\r\n")
    _T("  直接把这个 zip 发研发即可。\r\n")
    _T("  单实例：同名 exe 只允许开一个（两个实例会互相抢显示模式）；需要多开用 --multi。\r\n")
    _T("  测试画面新增：单像素棋盘（DSC 伪影）与细纹渐变（色带/DSC），配合“链路实测/DSC 状态”一起看。\r\n")
    _T("  “导出报告”生成 txt，“导出HTML”生成带问题清单表格的网页报告。\r\n")
    _T("  另：命令行带一个 .bin 参数（AutoTiming32.exe xxx.edid）可校验外部 EDID 文件。\r\n")
    _T("\r\n【窗口尺寸 / 缩放】\r\n")
    _T("  界面默认跟随显示器 DPI：100% 缩放下客户区 600×396，150% 下自动放大到 900×594，\r\n")
    _T("  4K/5K 高缩放屏不会变成蚂蚁字；切分辨率或改缩放都不会被拉伸、错位。\r\n")
    _T("  想要固定大小可用命令行：AutoTiming32.exe --scale 100（或 125 / 150 / 200）。\r\n")
    _T("\r\n【快捷键】\r\n")
    _T("  L 开始循环 · P 暂停/继续 · B 停止并恢复 · A 全选/清空 · R 重新读取 EDID · E 导出 EDID\r\n")
    _T("  ESC 依次：关测试画面 → 停止循环并恢复 → 切回手动双击前的分辨率\r\n");

/* ==================================================================== */
/*  应用模式                                                             */
/* ==================================================================== */
/* 回读当前模式，判断切换是否真的生效。
   ChangeDisplaySettingsEx 返回 SUCCESSFUL 只代表“请求被接受”：显卡驱动做
   “就近匹配”时（要 144Hz 却给了 120Hz）照样返回成功。不校验就会把没切成的
   模式记成成功，检测工具的结论直接失真。
   返回 1=完全一致，0=没到位，-1=读不到（远程桌面/老驱动，不据此判失败）。 */
static int readback_check(const char *dev, DWORD w, DWORD h, DWORD f,
                          DWORD *aw, DWORD *ah, DWORD *af)
{
    DEVMODEA cur;
    if (!dev || !dev[0]) return -1;
    ZeroMemory(&cur, sizeof(cur)); cur.dmSize = sizeof(cur);
    if (!EnumDisplaySettingsA(dev, ENUM_CURRENT_SETTINGS, &cur)) return -1;
    if (aw) *aw = cur.dmPelsWidth;
    if (ah) *ah = cur.dmPelsHeight;
    if (af) *af = cur.dmDisplayFrequency;
    if (cur.dmPelsWidth == w && cur.dmPelsHeight == h && cur.dmDisplayFrequency == f) return 1;
    return 0;
}

/* ChangeDisplaySettingsEx 的失败码 → 人话（现场看到“切换失败”能立刻分辨原因） */
static const TCHAR *cds_reason(LONG r)
{
    switch (r) {
    case DISP_CHANGE_BADMODE:     return _T("显示器/驱动不支持该时序");
    case DISP_CHANGE_BADFLAGS:    return _T("参数标志无效");
    case DISP_CHANGE_BADPARAM:    return _T("参数错误");
    case DISP_CHANGE_RESTART:     return _T("需重启系统才生效");
    case DISP_CHANGE_NOTUPDATED:  return _T("无法写入注册表");
    case DISP_CHANGE_FAILED:      return _T("驱动拒绝切换");
    case DISP_CHANGE_BADDUALVIEW: return _T("双屏模式下不支持");
    default:                      return _T("未知原因");
    }
}

/* 列表「备注」列用的失败原因短写法：cds_reason() 的“显示器/驱动不支持该时序”
   太长（86px 起），和编码位深拼在一起会超列宽。这里统一压到 6 个字以内。 */
static const TCHAR *cds_reason_short(LONG r)
{
    switch (r) {
    case DISP_CHANGE_BADMODE:     return _T("✘不支持该时序");
    case DISP_CHANGE_BADFLAGS:    return _T("✘参数无效");
    case DISP_CHANGE_BADPARAM:    return _T("✘参数错误");
    case DISP_CHANGE_RESTART:     return _T("✘需重启");
    case DISP_CHANGE_NOTUPDATED:  return _T("✘无法写注册表");
    case DISP_CHANGE_FAILED:      return _T("✘驱动拒绝");
    case DISP_CHANGE_BADDUALVIEW: return _T("✘双屏不支持");
    default:                      return _T("✘切换失败");
    }
}

static int apply_mode(int idx, BOOL test_only, BOOL persist)
{
    DEVMODEA dm; LONG r; const Mode *m = &g_modes[idx];
    const char *dev = sel_dev();
    DWORD fl;

    g_lastApplyCode = 0;
    g_lastAw = g_lastAh = g_lastAf = 0;

    ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
    dm.dmFields = DM_BITSPERPEL | DM_PELSWIDTH | DM_PELSHEIGHT | DM_DISPLAYFREQUENCY;
    dm.dmBitsPerPel = 32;
    dm.dmPelsWidth = m->w; dm.dmPelsHeight = m->h;
    dm.dmDisplayFrequency = m->freq;

    /* 防呆：拿不到所选显示器的设备名时（枚举异常），绝不能传 NULL 给
       ChangeDisplaySettingsEx —— 传 NULL 等于“对主显示器操作”，
       那就会出现“切副屏、主屏却黑了一下”的怪象。 */
    if (!g_multiAll && (!dev || !dev[0])) return APPLY_REJECT;

    /* 已经是这个模式就别再切了：每次切换 Windows 都会重排整个桌面，
       所有屏都要重新同步一次（主屏也会黑一下）。跳过无变化的切换能少闪很多次。 */
    if (!test_only && !g_multiAll && dev && dev[0]) {
        DEVMODEA cur;
        ZeroMemory(&cur, sizeof(cur)); cur.dmSize = sizeof(cur);
        if (EnumDisplaySettingsA(dev, ENUM_CURRENT_SETTINGS, &cur) &&
            cur.dmPelsWidth == dm.dmPelsWidth &&
            cur.dmPelsHeight == dm.dmPelsHeight &&
            cur.dmDisplayFrequency == dm.dmDisplayFrequency &&
            cur.dmBitsPerPel == dm.dmBitsPerPel) {
            g_lastAw = cur.dmPelsWidth; g_lastAh = cur.dmPelsHeight;
            g_lastAf = cur.dmDisplayFrequency;
            return APPLY_SKIP;           /* 无操作：不触发系统重排，也不算一次切换 */
        }
    }

    /* 多屏同时切换：同一组时序挨个试，能切的那几台一起切，切不了的就跳过 */
    if (g_multiAll) {
        int k, ok = 0;
        for (k = 0; k < g_tmonN; k++) {
            DEVMODEA d2;
            const char *d = g_tmon[k].devName;
            if (!d || !d[0]) continue;
            ZeroMemory(&d2, sizeof(d2)); d2.dmSize = sizeof(d2);
            d2.dmFields = dm.dmFields;
            d2.dmBitsPerPel = dm.dmBitsPerPel;
            d2.dmPelsWidth = dm.dmPelsWidth;
            d2.dmPelsHeight = dm.dmPelsHeight;
            d2.dmDisplayFrequency = dm.dmDisplayFrequency;
            if (ChangeDisplaySettingsExA(d, &d2, NULL, CDS_TEST, NULL) != DISP_CHANGE_SUCCESSFUL)
                continue;                     /* 这台不支持该时序：跳过，不影响其它屏 */
            if (test_only) { ok++; continue; }
            if (ChangeDisplaySettingsExA(d, &d2, NULL,
                    CDS_NORESET | (persist ? CDS_UPDATEREGISTRY : 0), NULL)
                == DISP_CHANGE_SUCCESSFUL) ok++;
        }
        /* 全部先不生效（NORESET），最后一次性提交：系统只重排一次桌面，
           比逐台生效少闪好几次 */
        if (!test_only && ok > 0)
            ChangeDisplaySettingsExA(NULL, NULL, NULL, 0, NULL);
        if (!test_only && ok > 0 && !persist) {
            g_lastW = m->w; g_lastH = m->h; g_lastF = m->freq; g_hasLast = TRUE;
        }
        return ok > 0 ? APPLY_OK : APPLY_REJECT;
    }

    r = ChangeDisplaySettingsExA(dev, &dm, NULL, CDS_TEST, NULL);
    if (r != DISP_CHANGE_SUCCESSFUL) { g_lastApplyCode = r; return APPLY_REJECT; }
    if (test_only) return APPLY_OK;
    /* persist=TRUE 写注册表（双击手动切换，关闭/重启保留）；
       persist=FALSE 仅本次会话（循环，停止后恢复） */
    fl = persist ? CDS_UPDATEREGISTRY : 0;
    r = ChangeDisplaySettingsExA(dev, &dm, NULL, fl, NULL);
    if (r != DISP_CHANGE_SUCCESSFUL) { g_lastApplyCode = r; return APPLY_REJECT; }
    if (r == DISP_CHANGE_SUCCESSFUL && !persist) {
        g_lastW = m->w; g_lastH = m->h; g_lastF = m->freq; g_hasLast = TRUE;
    }

    /* 关键一步：回读确认。驱动“就近匹配”时这里会不一致。 */
    {
        DWORD aw = 0, ah = 0, af = 0;
        int v = readback_check(dev, m->w, m->h, m->freq, &aw, &ah, &af);
        g_lastAw = aw; g_lastAh = ah; g_lastAf = af;
        if (v == 0) return APPLY_MISMATCH;
    }

    /* 位深/颜色编码没有可靠的公开切换接口（「位深展开」已整体移除）：
       这里不再做位深核对，也不擅自开 HDR —— 切模式绝不改用户画面设置。 */
    /* 链路速率是跟着模式走的（540Hz 要 HBR3+DSC，60Hz 可能只有 HBR2），
       切完必须让实测数据失效，下次看报告时重测 —— 否则报告里的
       链路预算 / DSC 结论一直是启动时那个模式的。 */
    link_invalidate();
    return APPLY_OK;
}

/* ==================================================================== */
/*  全屏测试画面                                                         */
/* ==================================================================== */

#define TEST_CLASS _T("AutoTiming32TestWnd")


static const COLORREF g_solidCol[5] = {
    RGB(255, 0, 0), RGB(0, 255, 0), RGB(0, 0, 255), RGB(255, 255, 255), RGB(0, 0, 0)
};
static const TCHAR *g_solidName[5] = { _T("红"), _T("绿"), _T("蓝"), _T("白"), _T("黑") };
static const int    g_checkCell[4] = { 1, 2, 8, 32 };

typedef struct { const char *dev; RECT rc; BOOL found; } MonFind;

static BOOL CALLBACK mon_enum_proc(HMONITOR hm, HDC dc, LPRECT r, LPARAM lp)
{
    MonFind *mf = (MonFind *)lp;
    MONITORINFOEXA mi;
    (void)dc; (void)r;
    ZeroMemory(&mi, sizeof(mi)); mi.cbSize = sizeof(mi);
    if (GetMonitorInfoA(hm, (MONITORINFO *)&mi)) {
        if (!mf->dev || !mf->dev[0] || _stricmp(mi.szDevice, mf->dev) == 0) {
            mf->rc = mi.rcMonitor;
            mf->found = TRUE;
            return FALSE;
        }
    }
    return TRUE;
}

/* 取某显示器（\\.\DISPLAYn）的整屏矩形；找不到则退回主屏 */
static BOOL monitor_rect_for_dev(const char *dev, RECT *out)
{
    MonFind mf;
    ZeroMemory(&mf, sizeof(mf));
    mf.dev = dev;
    EnumDisplayMonitors(NULL, NULL, mon_enum_proc, (LPARAM)&mf);
    if (mf.found) { *out = mf.rc; return TRUE; }
    {
        POINT p; HMONITOR hm; MONITORINFO mi;
        p.x = 0; p.y = 0;
        hm = MonitorFromPoint(p, MONITOR_DEFAULTTOPRIMARY);
        ZeroMemory(&mi, sizeof(mi)); mi.cbSize = sizeof(mi);
        if (GetMonitorInfoA(hm, &mi)) { *out = mi.rcMonitor; return TRUE; }
    }
    return FALSE;
}

static void grad_init(void)
{
    BITMAPINFO bi; BYTE *bits = NULL; HDC dc; int i;
    if (g_gradBm) return;
    ZeroMemory(&bi, sizeof(bi));
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bi.bmiHeader.biWidth = 256;
    bi.bmiHeader.biHeight = 1;
    bi.bmiHeader.biPlanes = 1;
    bi.bmiHeader.biBitCount = 32;
    bi.bmiHeader.biCompression = BI_RGB;
    dc = GetDC(NULL);
    g_gradBm = CreateDIBSection(dc, &bi, DIB_RGB_COLORS, (void **)&bits, NULL, 0);
    ReleaseDC(NULL, dc);
    if (!g_gradBm || !bits) return;
    for (i = 0; i < 256; i++) {
        bits[i * 4 + 0] = (BYTE)i;
        bits[i * 4 + 1] = (BYTE)i;
        bits[i * 4 + 2] = (BYTE)i;
        bits[i * 4 + 3] = 0xFF;
    }
    g_gradDc = CreateCompatibleDC(NULL);
    if (g_gradDc) SelectObject(g_gradDc, g_gradBm);
}

/* 2×2 方格图案画刷（白/黑），用打包 DIB 生成，alpha 已写死 */
static HBRUSH make_checker_brush(int cell)
{
    int w = cell * 2, h = cell * 2, y, x, stride = w * 4;
    BITMAPINFOHEADER bi; BYTE *packed, *pix; HBRUSH br;
    packed = (BYTE *)malloc(sizeof(BITMAPINFOHEADER) + (size_t)stride * (size_t)h);
    if (!packed) return NULL;
    ZeroMemory(&bi, sizeof(bi));
    bi.biSize = sizeof(BITMAPINFOHEADER);
    bi.biWidth = w; bi.biHeight = h;
    bi.biPlanes = 1; bi.biBitCount = 32; bi.biCompression = BI_RGB;
    memcpy(packed, &bi, sizeof(bi));
    pix = packed + sizeof(BITMAPINFOHEADER);
    for (y = 0; y < h; y++)
        for (x = 0; x < w; x++) {
            BYTE v = (BYTE)((((x / cell) + (y / cell)) & 1) ? 255 : 0);
            BYTE *p = pix + (size_t)y * (size_t)stride + (size_t)x * 4;
            p[0] = v; p[1] = v; p[2] = v; p[3] = 0xFF;
        }
    br = CreateDIBPatternBrushPt(packed, DIB_RGB_COLORS);
    free(packed);
    return br;
}

/* 单像素棋盘：1px 黑白交替。DSC 压缩块效应、像素响应/过驱问题在这张图上最容易显形 */
static void draw_checker1(HDC dc, const RECT *rc)
{
    if (!g_brCheck1) g_brCheck1 = make_checker_brush(1);
    if (g_brCheck1) {
        FillRect(dc, rc, g_brCheck1);
    } else {
        SetDCBrushColor(dc, RGB(128, 128, 128));
        FillRect(dc, rc, (HBRUSH)GetStockObject(DC_BRUSH));
    }
}

/* 细纹渐变：横向渐变上叠加 1 像素竖纹（相邻灰阶差 1 级）。
   整屏同色渐变最能看出色带（banding）与 DSC/YCrCb 引起的块状伪影。 */
static void draw_finetex(HDC dc, const RECT *rc)
{
    int W = rc->right - rc->left, H = rc->bottom - rc->top;
    BITMAPINFO bi;
    HDC mem;
    HBITMAP bm, old;
    void *bits = NULL;
    int x, y, stride;
    if (W <= 0 || H <= 0) return;
    ZeroMemory(&bi, sizeof(bi));
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bi.bmiHeader.biWidth = W;
    bi.bmiHeader.biHeight = -H;                 /* 自上而下 */
    bi.bmiHeader.biPlanes = 1;
    bi.bmiHeader.biBitCount = 32;
    bi.bmiHeader.biCompression = BI_RGB;
    mem = CreateCompatibleDC(dc);
    if (!mem) return;
    bm = CreateDIBSection(dc, &bi, DIB_RGB_COLORS, &bits, NULL, 0);
    if (!bm || !bits) { if (bm) DeleteObject(bm); DeleteDC(mem); return; }
    old = (HBITMAP)SelectObject(mem, bm);
    stride = W * 4;
    for (y = 0; y < H; y++) {
        BYTE *row = (BYTE *)bits + (size_t)y * (size_t)stride;
        for (x = 0; x < W; x++) {
            int v = 96 + (int)((long long)x * 64 / (W > 0 ? W : 1));   /* 96..159 渐变 */
            if (x & 1) v += 1;                                          /* 1px 竖纹 */
            if (v > 255) v = 255;
            row[x * 4 + 0] = (BYTE)v;
            row[x * 4 + 1] = (BYTE)v;
            row[x * 4 + 2] = (BYTE)v;
            row[x * 4 + 3] = 0xFF;
        }
    }
    BitBlt(dc, rc->left, rc->top, W, H, mem, 0, 0, SRCCOPY);
    SelectObject(mem, old);
    DeleteObject(bm);
    DeleteDC(mem);
}

static void pattern_brushes_init(void)
{
    int i;
    grad_init();
    for (i = 0; i < 4; i++)
        if (!g_brCheck[i]) g_brCheck[i] = make_checker_brush(g_checkCell[i]);
}

static int pat_seq_len(int mode)
{
    switch (mode) {
    case PAT_SOLID: return 5;
    case PAT_ALL:   return 7;
    case PAT_GRAY:
    case PAT_CHECKER:
    case PAT_CHECKER1:
    case PAT_FINETEX: return 1;
    }
    return 0;
}

/* 第 stage 张画面：pid 0=纯色(用 col) 1=灰阶 2=棋盘格 */
static int pat_look(int mode, int stage, COLORREF *col, const TCHAR **name)
{
    int s;
    switch (mode) {
    case PAT_SOLID:
        s = ((stage % 5) + 5) % 5;
        *col = g_solidCol[s]; *name = g_solidName[s];
        return 0;
    case PAT_GRAY:
        *col = RGB(128, 128, 128); *name = _T("灰阶"); return 1;
    case PAT_CHECKER:
        *col = RGB(128, 128, 128); *name = _T("棋盘格"); return 2;
    case PAT_CHECKER1:
        *col = RGB(128, 128, 128); *name = _T("单像素棋盘"); return 3;
    case PAT_FINETEX:
        *col = RGB(128, 128, 128); *name = _T("细纹渐变"); return 4;
    case PAT_ALL:
        s = ((stage % 7) + 7) % 7;
        if (s < 5) { *col = g_solidCol[s]; *name = g_solidName[s]; return 0; }
        if (s == 5) { *col = RGB(128, 128, 128); *name = _T("灰阶"); return 1; }
        *col = RGB(128, 128, 128); *name = _T("棋盘格"); return 2;
    }
    *col = RGB(0, 0, 0); *name = _T("-");
    return 0;
}

/* 左上角标签（深底白字，清晰可读） */
static void draw_tag(HDC dc, int x, int y, const TCHAR *text)
{
    SIZE sz; RECT r;
    HFONT old = (HFONT)SelectObject(dc, g_uiFont);
    GetTextExtentPoint32(dc, text, (int)_tcslen(text), &sz);
    r.left = x; r.top = y;
    r.right = x + sz.cx + 14; r.bottom = y + sz.cy + 8;
    SetDCBrushColor(dc, RGB(24, 24, 28));
    FillRect(dc, &r, (HBRUSH)GetStockObject(DC_BRUSH));
    SetBkMode(dc, TRANSPARENT);
    SetTextColor(dc, RGB(255, 255, 255));
    TextOut(dc, x + 7, y + 4, text, (int)_tcslen(text));
    SelectObject(dc, old);
}

static void fill_solid(HDC dc, const RECT *rc, COLORREF col)
{
    SetDCBrushColor(dc, col);
    FillRect(dc, rc, (HBRUSH)GetStockObject(DC_BRUSH));
}

/* 灰阶：上 45% 平滑渐变、中 30% 16 级阶梯、下 25% 0-15 黑阶 */
static void draw_gray(HDC dc, const RECT *rc)
{
    int W = rc->right - rc->left, H = rc->bottom - rc->top;
    int y0 = rc->top, y1 = rc->top + H * 45 / 100, y2 = rc->top + H * 75 / 100;
    RECT r; int i;
    if (W <= 0 || H <= 4) return;
    if (g_gradDc)
        StretchBlt(dc, rc->left, y0, W, y1 - y0, g_gradDc, 0, 0, 256, 1, SRCCOPY);
    else
        fill_solid(dc, rc, RGB(128, 128, 128));
    for (i = 0; i < 16; i++) {
        int v = i * 255 / 15;
        r.left = rc->left + W * i / 16;
        r.right = rc->left + W * (i + 1) / 16;
        r.top = y1; r.bottom = y2;
        SetDCBrushColor(dc, RGB(v, v, v));
        FillRect(dc, &r, (HBRUSH)GetStockObject(DC_BRUSH));
    }
    for (i = 0; i < 16; i++) {
        r.left = rc->left + W * i / 16;
        r.right = rc->left + W * (i + 1) / 16;
        r.top = y2; r.bottom = rc->bottom;
        SetDCBrushColor(dc, RGB(i, i, i));
        FillRect(dc, &r, (HBRUSH)GetStockObject(DC_BRUSH));
    }
    draw_tag(dc, rc->left + 10, rc->top + 10, _T("灰阶: 上渐变 0-255 / 中 16 级阶梯 / 下 0-15 黑阶"));
}

/* 棋盘格：四个象限分别是 1、2、8、32 像素方格 */
static void draw_checker(HDC dc, const RECT *rc)
{
    int W = rc->right - rc->left, H = rc->bottom - rc->top;
    int i, j;
    TCHAR lb[32];
    for (j = 0; j < 2; j++)
        for (i = 0; i < 2; i++) {
            int idx = j * 2 + i;
            RECT r;
            r.left = rc->left + W * i / 2;
            r.right = rc->left + W * (i + 1) / 2;
            r.top = rc->top + H * j / 2;
            r.bottom = rc->top + H * (j + 1) / 2;
            if (g_brCheck[idx]) {
                HBRUSH old = (HBRUSH)SelectObject(dc, g_brCheck[idx]);
                PatBlt(dc, r.left, r.top, r.right - r.left, r.bottom - r.top, PATCOPY);
                SelectObject(dc, old);
            } else {
                fill_solid(dc, &r, RGB(128, 128, 128));
            }
            XSNPRINTF(lb, sizeof(lb) / sizeof(TCHAR), _T("%d 像素方格"), g_checkCell[idx]);
            draw_tag(dc, r.left + 10, r.top + 10, lb);
        }
    /* 象限分隔线（中性灰，避免被误当成画面异常） */
    fill_solid(dc, &(RECT){ rc->left + W / 2 - 1, rc->top, rc->left + W / 2, rc->bottom }, RGB(96, 96, 96));
    fill_solid(dc, &(RECT){ rc->left, rc->top + H / 2 - 1, rc->right, rc->top + H / 2 }, RGB(96, 96, 96));
}

static void test_ensure_window(HWND owner)
{
    static BOOL reg = FALSE;
    HINSTANCE hInst = (HINSTANCE)GetModuleHandleW(NULL);
    if (g_testWnd) return;
    if (!reg) {
        WNDCLASSW wc;
        ZeroMemory(&wc, sizeof(wc));
        wc.style = CS_HREDRAW | CS_VREDRAW;
        wc.lpfnWndProc = TestWndProc;
        wc.hInstance = hInst;
        wc.hCursor = LoadCursor(NULL, IDC_ARROW);
        wc.hbrBackground = (HBRUSH)GetStockObject(BLACK_BRUSH);
        wc.lpszClassName = TEST_CLASS;
        RegisterClassW(&wc);
        reg = TRUE;
    }
    g_testWnd = CreateWindowExW(WS_EX_TOPMOST | WS_EX_TOOLWINDOW, TEST_CLASS,
                                _T("Auto Timing 测试画面"), WS_POPUP,
                                0, 0, 100, 100, owner, NULL, hInst, NULL);
}

/* 定位到所选显示器整屏、显示并立即重绘（每切一组 timing 调用一次） */
static void pattern_show(HWND hwnd)
{
    RECT mr; int pid; COLORREF col; const TCHAR *nm; int len = pat_seq_len(g_patMode);
    DEVMODEA dm; DWORD cw = 0, ch = 0, cf = 0, hits = 0; int k;

    if (g_patMode == PAT_OFF) return;
    test_ensure_window(hwnd);
    if (!g_testWnd) return;
    if (!monitor_rect_for_dev(sel_dev(), &mr)) return;

    /* 关键：整屏覆盖“所选显示器”，分辨率切换后重新定位；置顶且不抢焦点 */
    SetWindowPos(g_testWnd, HWND_TOPMOST, mr.left, mr.top,
                 mr.right - mr.left, mr.bottom - mr.top,
                 SWP_SHOWWINDOW | SWP_NOACTIVATE);
    g_patVisible = TRUE;

    ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
    if (EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &dm)) {
        cw = dm.dmPelsWidth; ch = dm.dmPelsHeight; cf = dm.dmDisplayFrequency;
    }
    for (k = 0; k < g_nmodes; k++)
        if (g_modes[k].w == cw && g_modes[k].h == ch &&
            (g_modes[k].freq == cf || g_modes[k].freq == cf + 1)) {
            /* 容忍驱动把 120Hz 报成 119Hz：仍能对上那一行 */
            hits = hit_count_mode(k);
            break;
        }
    pid = pat_look(g_patMode, g_patStage, &col, &nm);
    (void)pid;
    XSNPRINTF(g_testInfo, sizeof(g_testInfo) / sizeof(TCHAR),
        _T("%lu\u00d7%lu @ %luHz   第 %d/%d 张: %s   本组已切 %lu 次   单击画面/按 ESC 关闭"),
        (unsigned long)cw, (unsigned long)ch, (unsigned long)cf,
        (len > 0 ? (g_patStage % len) + 1 : 1), (len > 0 ? len : 1), nm,
        (unsigned long)hits);
    g_hintUntil = GetTickCount() + 2500;
    SetTimer(hwnd, 4, 2600, NULL);
    /* 模式刚切完的一瞬间显示器矩形可能还是旧的，稍后再校一次画面位置，
       否则全屏画面会出现一侧黑边 / 整体偏移 */
    SetTimer(hwnd, 6, 350, NULL);
    InvalidateRect(g_testWnd, NULL, TRUE);
    UpdateWindow(g_testWnd);
}

/* 重新把测试画面铺满“所选显示器”。幂等，可反复调用。
   切分辨率后 EnumDisplayMonitors 给出的矩形会滞后几百毫秒，只靠
   WM_DISPLAYCHANGE 里那一次 SetWindowPos 经常留下黑边或偏移。 */
static void pattern_reposition(void)
{
    RECT mr;
    if (!g_testWnd || !g_patVisible) return;
    if (!monitor_rect_for_dev(sel_dev(), &mr)) return;
    if (mr.right - mr.left <= 0 || mr.bottom - mr.top <= 0) return;
    SetWindowPos(g_testWnd, HWND_TOPMOST, mr.left, mr.top,
                 mr.right - mr.left, mr.bottom - mr.top,
                 SWP_SHOWWINDOW | SWP_NOACTIVATE);
    /* 不擦底、不整屏强制刷：图案本身会铺满整个客户区，
       擦底只会让相机多拍到一次“先黑/先白再出图”。 */
    RedrawWindow(g_testWnd, NULL, NULL,
                 RDW_INVALIDATE | RDW_NOERASE | RDW_UPDATENOW);
}

/* 换到下一张画面（切换 timing 时、或停留时间内子计时器触发时） */
static void pattern_advance(HWND hwnd)
{
    if (g_patMode == PAT_OFF) return;
    g_patStage++;
    pattern_show(hwnd);
}

static void pattern_hide(HWND hwnd)
{
    KillTimer(hwnd, 3);
    KillTimer(hwnd, 4);
    KillTimer(hwnd, 6);
    g_patVisible = FALSE;
    if (g_testWnd) ShowWindow(g_testWnd, SW_HIDE);
}

static void pattern_destroy(void)
{
    if (g_testWnd) { DestroyWindow(g_testWnd); g_testWnd = NULL; }
    g_patVisible = FALSE;
}

/* 用户主动关闭测试画面（单击画面 / ESC） */
static void pattern_close_by_user(HWND hwnd)
{
    HWND mw = g_mainWnd ? g_mainWnd : hwnd;
    g_patMode = PAT_OFF;
    pattern_hide(mw);
    if (g_cmbPat) SendMessage(g_cmbPat, CB_SETCURSEL, 0, 0);
    /* 若焦点还在隐藏掉的测试窗口上，交还给主窗口，否则再按 ESC 主窗口收不到 */
    if (g_testWnd && GetFocus() == g_testWnd) SetFocus(mw);
    update_status();
    if (g_looping) g_patClosedByUser = TRUE;   /* 提示由 update_status 常驻渲染 */
}

/* 下拉框切换测试画面类型 */
static void pattern_set_mode(HWND hwnd, int mode)
{
    g_patMode = mode;
    g_patStage = 0;
    if (mode != PAT_OFF) g_patClosedByUser = FALSE;
    if (mode == PAT_OFF) {
        /* \u5173\u95ed\uff1a\u7acb\u5373\u6536\u8d77\u753b\u9762 */
        pattern_hide(hwnd);
    } else if (g_looping) {
        /* \u5faa\u73af\u4e2d\u6539\u7c7b\u578b\uff1a\u7acb\u5373\u5207\u6362\u5230\u65b0\u753b\u9762 */
        pattern_brushes_init();
        if (pat_seq_len(mode) > 1) {
            int ms = (g_timerSec * 1000) / pat_seq_len(mode);
            if (ms < 800) ms = 800;
            SetTimer(hwnd, 3, (UINT)ms, NULL);
        } else {
            KillTimer(hwnd, 3);
        }
        pattern_show(hwnd);
    } else {
        /* \u672a\u5f00\u59cb\u5faa\u73af\uff1a\u53ea\u8bb0\u4e0b\u9009\u62e9\uff0c\u753b\u9762\u7b49\u201c\u5f00\u59cb\u5faa\u73af\u201d\u540e\u518d\u663e\u793a */
        pattern_brushes_init();
        pattern_hide(hwnd);
        KillTimer(hwnd, 4);
    }
    update_status();
}

static LRESULT CALLBACK TestWndProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp)
{
    switch (msg) {
    case WM_ERASEBKGND:
        return 1;

    case WM_PAINT: {
        PAINTSTRUCT ps;
        HDC dc = BeginPaint(hwnd, &ps);
        RECT rc; COLORREF col; const TCHAR *nm; int pid;
        GetClientRect(hwnd, &rc);
        pid = pat_look(g_patMode, g_patStage, &col, &nm);
        if (pid == 1)      draw_gray(dc, &rc);
        else if (pid == 2) draw_checker(dc, &rc);
        else if (pid == 3) draw_checker1(dc, &rc);
        else if (pid == 4) draw_finetex(dc, &rc);
        else               fill_solid(dc, &rc, col);
        if (g_testInfo[0] && GetTickCount() < g_hintUntil)
            draw_tag(dc, rc.left + 10, rc.top + 10, g_testInfo);
        EndPaint(hwnd, &ps);
        return 0; }

    case WM_LBUTTONDOWN:
    case WM_RBUTTONDOWN:
    case WM_MBUTTONDOWN:
        pattern_close_by_user(hwnd);
        return 0;

    case WM_KEYDOWN:
        if (wp == VK_ESCAPE || wp == VK_SPACE) { pattern_close_by_user(hwnd); return 0; }
        break;

    case WM_SETCURSOR:
        SetCursor(LoadCursor(NULL, IDC_ARROW));
        return TRUE;

    case WM_DISPLAYCHANGE:
        if (g_patVisible) {
            /* 立刻校一次，再延迟校一次（显示器矩形刷新有滞后） */
            pattern_reposition();
            if (g_mainWnd) SetTimer(g_mainWnd, 6, 450, NULL);
        }
        return 0;

    case WM_DESTROY:
        g_testWnd = NULL;
        g_patVisible = FALSE;
        return 0;
    }
    return DefWindowProc(hwnd, msg, wp, lp);
}

/* ==================================================================== */
/*  循环                                                                 */
/* ==================================================================== */

static void collect_selection(void)
{
    int i;
    g_loopCount = 0;
    for (i = 0; i < g_nmodes && g_loopCount < MAX_MODES; i++)
        if (row_checked(i)) g_loopOrder[g_loopCount++] = i;
}

static void sync_pause_button(void);   /* loop_set_ui_enabled 里要用 */
static void sync_scale_combo(void);    /* 重建后同步“界面缩放”下拉显示 */
static int combo_field_height(void);
static int check_box_height(void);
static void sync_max_button(void);
static void ensure_window_matches_scale(HWND hwnd);   /* stop_loop 里要用 */
static void apply_pseudo_max(HWND hwnd);
static BOOL window_fits_workarea(HWND hwnd);
static BOOL restore_mode_retry(const char *dev, DWORD w, DWORD h, DWORD f, DWORD bpp);
static void apply_layout_dpi(HWND hwnd, UINT dpi);    /* 统一缩放入口 */
static void invalidate_bottom_row(void);   /* WM_DISPLAYCHANGE 里要用 */

static void loop_set_ui_enabled(BOOL looping)
{
    EnableWindow(g_btnLoop, !looping);
    EnableWindow(g_btnBreak, looping);
    if (g_btnPause) EnableWindow(g_btnPause, looping ? TRUE : FALSE);
    if (!looping) { g_paused = FALSE; g_pauseAccum = 0; }
    sync_pause_button();
    EnableWindow(g_edit, !looping);
    EnableWindow(g_cmbStrat, !looping);
    EnableWindow(g_combo, !looping);
    EnableWindow(g_btnRefresh, !looping);
    EnableWindow(g_btnAll, !looping);
    EnableWindow(g_btnSelHi, !looping);
    /* 下面两个会重建 g_modes，而循环顺序表 g_loopOrder 存的是 g_modes 的下标，
       循环中一改就会切错模式（甚至越界）。循环期间禁用。 */
    if (g_chkEdid)   EnableWindow(g_chkEdid, !looping);
    if (g_cmbScale)  EnableWindow(g_cmbScale, !looping);
}

static void start_loop(HWND hwnd)
{
    TCHAR txt[8]; int sec, i;

    if (g_looping) return;   /* 已在循环：忽略重复的“开始循环” */
    g_patClosedByUser = FALSE;

    collect_selection();
    g_manPrevValid = FALSE;        /* 进循环后由循环自己的“停止并恢复”负责 */
    if (g_btnBreak) EnableWindow(g_btnBreak, FALSE);
    g_paused = FALSE; g_pauseAccum = 0; g_pauseStart = 0;   /* 新一轮：暂停状态清零 */
    g_lastStepTick = GetTickCount();
    if (g_loopCount == 0) {
        MessageBox(hwnd, _T("请先在列表中勾选要循环切换的模式。\n")
                          _T("（可点“全选”或“仅选高刷”快速勾选）"),
                   _T("自动切换显示器模式"), MB_OK | MB_ICONINFORMATION);
        return;
    }
    sec = g_timerSec;
    if (GetWindowText(g_edit, txt, sizeof(txt) / sizeof(TCHAR)) > 0) {
        sec = _ttoi(txt);
        if (sec < 1) sec = 1;
        if (sec > 99) sec = 99;
        g_timerSec = sec;
    }

    /* 关键：先按“所选模式里最小的那档”把窗口缩到放得下。
       否则循环中途切到小分辨率时，布局要临时缩小/窗口被挤小 ——
       相机就会看到窗口尺寸/内容跳变（错位、闪烁都来了）。
       在开始循环之前缩一次，整轮就稳定了。 */
    /* 注意：这里**不再**为了“适配最小分辨率”而重建界面 ——
       那会在按下“开始循环”的瞬间整界面重建一次（相机能看到撕裂/闪）。
       小分辨率由布局自愈在真正切过去时处理。 */
    g_preLoopFit = FALSE;

    /* 统计清零 + 记录本轮目标集合（用于覆盖率） */
    hits_reset();
    apply_log_reset();                 /* 每轮测试一份干净的切换记录 */
    g_statCycles = 0; g_statSwitches = 0; g_statFail = 0;
    g_statStartTick = GetTickCount(); g_statElapsed = 0;
    g_covN = 0;
    for (i = 0; i < g_loopCount; i++) {
        int li = g_loopOrder[i];
        g_cov[g_covN].w = g_modes[li].w;
        g_cov[g_covN].h = g_modes[li].h;
        g_cov[g_covN].f = g_modes[li].freq;
        g_cov[g_covN].fmt = g_modes[li].fmt;
        g_covN++;
    }
    build_plan();
    /* 多屏模式：逐台记下当前模式，停止后逐台还原 */
    g_origMultiN = 0;
    if (g_multiAll) {
        for (i = 0; i < g_tmonN && i < 16; i++) {
            DEVMODEA dm;
            ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
            if (!EnumDisplaySettingsA(g_tmon[i].devName, ENUM_CURRENT_SETTINGS, &dm)) continue;
            strncpy(g_origMulti[g_origMultiN].dev, g_tmon[i].devName, 31);
            g_origMulti[g_origMultiN].w = dm.dmPelsWidth;
            g_origMulti[g_origMultiN].h = dm.dmPelsHeight;
            g_origMulti[g_origMultiN].f = dm.dmDisplayFrequency;
            g_origMulti[g_origMultiN].bpp = dm.dmBitsPerPel;
            g_origMulti[g_origMultiN].has = TRUE;
            g_origMultiN++;
        }
    }
    g_looping = TRUE;
    /* 记下“开始循环前的模式”：万一进程被强杀/崩溃，下次启动能问一句要不要恢复。
       正常停止时由 stop_loop 清掉这个标记。 */
    pending_restore_write(g_origW, g_origH, g_origFreq, g_origBpp);
    loop_set_ui_enabled(TRUE);
    SetTimer(hwnd, 1, (UINT)g_timerSec * 1000, NULL);
    SetTimer(hwnd, 2, 1000, NULL);

    /* 第一组 */
    {
        int pos = next_plan_pos();
        int li = g_loopOrder[pos];
        int res;
        g_loopIdx = pos;
        res = apply_mode(li, FALSE, FALSE);
        hit_add_result(li, res);
        apply_log_add(li, res);
    }

    /* 测试画面跟随 */
    if (g_patMode != PAT_OFF) {
        g_patStage = -1;
        if (pat_seq_len(g_patMode) > 1) {
            int ms = (g_timerSec * 1000) / pat_seq_len(g_patMode);
            if (ms < 800) ms = 800;
            SetTimer(hwnd, 3, (UINT)ms, NULL);
        }
        pattern_advance(hwnd);
    }
    refresh_list_text(); update_status();
}

static void step_loop(HWND hwnd)
{
    int pos, li;
    if (!g_looping || g_loopCount == 0) return;
    pos = next_plan_pos();
    if (pos < 0 || pos >= g_loopCount) pos = 0;
    li = g_loopOrder[pos];
    g_loopIdx = pos;
    g_lastStepTick = GetTickCount();
    {
        int res = apply_mode(li, FALSE, FALSE);
        hit_add_result(li, res);
        apply_log_add(li, res);
    }
    if (g_patMode != PAT_OFF) {
        pattern_advance(hwnd);
        /* 模式真正生效后再把全屏画面校正一次，防止一侧黑边 / 整体偏移 */
        SetTimer(hwnd, 6, 350, NULL);
    }
    refresh_list_text(); update_status();
}

/* 恢复循环前的模式：多次重试 + 每次校验真的生效。
   以前只试一次，失败就退回“注册表默认值” —— 而那个默认值可能早被之前的手动切换改成了别的模式，
   于是循环结束会停在例如 2560x1440 而不是原来的 3840x2160。 */
static BOOL restore_mode_retry(const char *dev, DWORD w, DWORD h, DWORD f, DWORD bpp)
{
    int attempt;
    for (attempt = 0; attempt < 4; attempt++) {
        DEVMODEA dm, chk;
        ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
        dm.dmFields = DM_BITSPERPEL | DM_PELSWIDTH | DM_PELSHEIGHT | DM_DISPLAYFREQUENCY;
        dm.dmBitsPerPel = bpp ? bpp : 32;
        dm.dmPelsWidth = w; dm.dmPelsHeight = h; dm.dmDisplayFrequency = f;
        if (attempt >= 2)
            dm.dmFields = DM_BITSPERPEL | DM_PELSWIDTH | DM_PELSHEIGHT;   /* 不带刷新率再试 */
        ChangeDisplaySettingsExA(dev, &dm, NULL, 0, NULL);
        Sleep(attempt == 0 ? 120 : 200);
        ZeroMemory(&chk, sizeof(chk)); chk.dmSize = sizeof(chk);
        if (EnumDisplaySettingsA(dev, ENUM_CURRENT_SETTINGS, &chk)) {
            if (chk.dmPelsWidth == w && chk.dmPelsHeight == h &&
                (dm.dmFields & DM_DISPLAYFREQUENCY ? chk.dmDisplayFrequency == f : 1)) {
                /* 恢复成功后再写一次注册表：这样之后显示器断电重连(DC off/on)
                   也不会跳回循环里用过的某个模式 */
                ChangeDisplaySettingsExA(dev, &dm, NULL, CDS_UPDATEREGISTRY, NULL);
                return TRUE;
            }
        }
    }
    return FALSE;
}

static void stop_loop(HWND hwnd)
{
    BOOL wasLoop = g_looping;
    if (g_looping) {
        KillTimer(hwnd, 1); KillTimer(hwnd, 2);
        g_statElapsed = (GetTickCount() - g_statStartTick) / 1000;
        g_looping = FALSE;
        pending_restore_clear();       /* 正常停止：清掉“异常结束”标记 */
    }
    pattern_hide(hwnd);
    g_patClosedByUser = FALSE;
    /* 循环结束：把为适配最小分辨率而缩小的窗口/布局还原 */
    if (g_preLoopFit) {
        g_preLoopFit = FALSE;
        /* 顺序：先恢复窗口尺寸，再恢复比例并重建。
           反过来会在“窗口还很小”的时候重建，布局自愈把比例又压低，之后再也升不回来。 */
        if (g_preLoopRect.right > g_preLoopRect.left && g_preLoopRect.bottom > g_preLoopRect.top) {
            SetWindowPos(hwnd, NULL, g_preLoopRect.left, g_preLoopRect.top,
                         g_preLoopRect.right - g_preLoopRect.left,
                         g_preLoopRect.bottom - g_preLoopRect.top,
                         SWP_NOZORDER | SWP_NOACTIVATE);
        }
        if (g_preLoopDpi && g_preLoopDpi != g_dpi) {
            g_dpi = g_preLoopDpi;
            g_lastCliW = -1; g_lastCliH = -1; g_lastDpi = 0;
            rebuild_ui(hwnd);
        }
        clamp_window(hwnd);
        layout_all(hwnd);
        sync_scale_combo();
    }
    loop_set_ui_enabled(FALSE);
    ensure_window_matches_scale(hwnd);   /* 循环里被挤小了就长回来 */
    /* 注意顺序：这里不能先重建界面。循环期间桌面可能还停在很小的分辨率上，
       按那时的工作区算布局会把整个界面缩到很小的档位；模式恢复后又不再重建，
       就永久停在错的档位上。先恢复模式，等下面重算完布局再决定是否重建。 */
    /* 多屏：逐台恢复到自己原来的模式 */
    if (g_multiAll && g_origMultiN > 0) {
        int k;
        for (k = 0; k < g_origMultiN; k++) {
            DEVMODEA dm;
            ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
            dm.dmFields = DM_BITSPERPEL | DM_PELSWIDTH | DM_PELSHEIGHT | DM_DISPLAYFREQUENCY;
            dm.dmBitsPerPel = g_origMulti[k].bpp ? g_origMulti[k].bpp : 32;
            dm.dmPelsWidth = g_origMulti[k].w;
            dm.dmPelsHeight = g_origMulti[k].h;
            dm.dmDisplayFrequency = g_origMulti[k].f;
            ChangeDisplaySettingsExA(g_origMulti[k].dev, &dm, NULL, 0, NULL);
        }
        g_origMultiN = 0;
    }

    /* 仅循环结束才恢复：显式回到记录下来的原模式（不依赖注册表默认值） */
    if (wasLoop && g_hasOrig) {
        DEVMODEA dm; LONG r;
        ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
        dm.dmFields = DM_BITSPERPEL | DM_PELSWIDTH | DM_PELSHEIGHT | DM_DISPLAYFREQUENCY;
        dm.dmBitsPerPel = g_origBpp ? g_origBpp : 32;
        dm.dmPelsWidth = g_origW; dm.dmPelsHeight = g_origH;
        dm.dmDisplayFrequency = g_origFreq;
        r = ChangeDisplaySettingsExA(sel_dev(), &dm, NULL, 0, NULL);
        (void)r;
        if (!restore_mode_retry(sel_dev(), g_origW, g_origH, g_origFreq, g_origBpp)) {
            /* 精确恢复 + 重试都失败才退回注册表默认值 */
            DEVMODEA chk2; ZeroMemory(&chk2, sizeof(chk2)); chk2.dmSize = sizeof(chk2);
            if (!(EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &chk2) &&
                  chk2.dmPelsWidth == g_origW && chk2.dmPelsHeight == g_origH))
                ChangeDisplaySettingsExA(sel_dev(), NULL, NULL, 0, NULL);
        }
        /* 若驱动在循环期间把注册表默认值改成了本轮应用过的模式，
           一并修复回原值，做到“停止并恢复”后机器与开始前一致 */
        if (g_hasLast) {
            DEVMODEA cur; ZeroMemory(&cur, sizeof(cur)); cur.dmSize = sizeof(cur);
            if (EnumDisplaySettingsA(sel_dev(), ENUM_REGISTRY_SETTINGS, &cur) &&
                cur.dmPelsWidth == g_lastW && cur.dmPelsHeight == g_lastH &&
                cur.dmDisplayFrequency == g_lastF &&
                !(cur.dmPelsWidth == g_origW && cur.dmPelsHeight == g_origH &&
                  cur.dmDisplayFrequency == g_origFreq))
                ChangeDisplaySettingsExA(sel_dev(), &dm, NULL, CDS_UPDATEREGISTRY, NULL);
        }
        g_hasLast = FALSE;
    }
    /* 模式已经恢复：此时工作区/窗口 DPI 才是最终值，再重算布局。
       DPI 档位变了（或循环中攒下了重建请求）就整表重建，否则只做一次重排。 */
    g_sysDpi = get_window_dpi(hwnd);
    g_pendingRebuild = FALSE;
    /* 模式恢复后：按当前真实 DPI 把窗口和界面一起调正（这是“150% 真正生效”的关键） */
    {
        UINT want = compute_layout_dpi(g_sysDpi);
        RECT cr;
        GetClientRect(hwnd, &cr);
        if (want != g_dpi || !window_fits_workarea(hwnd) ||
            (cr.right - cr.left) < (int)((long)want * CLI_W / 96) ||
            (cr.bottom - cr.top) < (int)((long)want * CLI_H / 96)) {
            apply_layout_dpi(hwnd, want);
        } else {
            clamp_window(hwnd);
            layout_all(hwnd);
        }
    }
    refresh_list_text(); update_status();
    apply_pseudo_max(hwnd);                          /* 最大化状态：停止后仍撑满 */
    if (wasLoop && g_hasOrig) SetTimer(hwnd, 11, 900, NULL);   /* 900ms 后复核原模式 */
}

/* ==================================================================== */
/*  列表填充 / 勾选记忆                                                  */
/* ==================================================================== */

/* 重建列表前：记录当前每个模式的勾选状态（按 分辨率×刷新率） */
static void snapshot_selection(void)
{
    int i;
    g_selN = 0;
    for (i = 0; i < g_nmodes; i++) {
        if (ListView_GetItemCount(g_list) > i) {
            BOOL checked = row_checked(i);
            if (g_selN < MAX_MODES) {
                g_sel[g_selN].w = g_modes[i].w;
                g_sel[g_selN].h = g_modes[i].h;
                g_sel[g_selN].f = g_modes[i].freq;
                g_sel[g_selN].fmt = g_modes[i].fmt;
                g_sel[g_selN].checked = checked;
                g_selN++;
            }
        }
    }
    g_haveSel = TRUE;
}

/* 重建列表后：恢复勾选；之前没出现过的新模式按 defaultChecked 决定默认勾选与否 */
static void restore_selection(BOOL defaultChecked)
{
    int i;
    if (!g_haveSel) return;
    for (i = 0; i < g_nmodes; i++) {
        int j, state = defaultChecked ? 2 : 1;
        for (j = 0; j < g_selN; j++) {
            if (g_sel[j].w == g_modes[i].w && g_sel[j].h == g_modes[i].h
                && g_sel[j].f == g_modes[i].freq && g_sel[j].fmt == g_modes[i].fmt) {
                state = g_sel[j].checked ? 2 : 1; break;
            }
        }
        ListView_SetItemState(g_list, i,
            INDEXTOSTATEIMAGEMASK(state), LVIS_STATEIMAGEMASK);
    }
}

static void list_clamp_scroll(void);   /* fill_list 末尾要用 */
static void list_clamp_scroll(void);

/* 列表自检：读列表中心几个像素，若取到的颜色等于窗口/选项卡底色，
   说明这块根本没被画出来（保留了切换前的残留），立刻强制重画。
   这是最后一道兜底——之前的几次修补都没能 100% 命中“可见但没画”的情况。 */
static BOOL col_is_face(COLORREF c)
{
    int r, g, b;
    if (c == CLR_INVALID) return FALSE;
    r = GetRValue(c); g = GetGValue(c); b = GetBValue(c);
    if (r < 230 || r > 252) return FALSE;
    if (abs(r - g) > 4 || abs(g - b) > 4) return FALSE;
    return TRUE;                      /* 240/249 这类“界面底色” */
}

static int  g_scW = -1, g_scH = 0;
static UINT g_scDpi = 0;

/* 整窗强制重绘：尺寸/DPI 变过之后如果漏了重绘，旧画面会留在新画面下面，
   表现就是控件互相压着（4K 150% 那次）。 */
static void enforce_window_size(HWND hwnd);   /* 自检里要用 */
static void clamp_window(HWND hwnd);

/* 底部这一行（缩放/多屏/EDID 过滤）是父窗口自绘区域的邻居：
   切换分辨率或重排时，父窗口的重绘会把它们的文字盖掉、只剩方框，
   鼠标扫过才恢复。这里在每次重排/分辨率变化后显式让它们各画一遍。 */
static void repaint_bottom_row(void)
{
    HWND w[5];
    int i;
    w[0] = g_lblScale; w[1] = g_cmbScale; w[2] = g_chkMulti; w[3] = g_chkEdid;
    w[4] = g_chkFreezeCnt;                 /* 新增控件必须一起提 Z 序 + 重绘 */
    for (i = 0; i < 5; i++) {
        if (!w[i] || !IsWindowVisible(w[i])) continue;
        /* 先提到 Z 序最前：选项卡在重绘时会把它们盖掉（只剩方框、文字没了） */
        SetWindowPos(w[i], HWND_TOP, 0, 0, 0, 0,
                     SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        /* 不擦底：控件自己在 WM_PAINT 里画背景，擦了反而会闪一帧 */
        InvalidateRect(w[i], NULL, FALSE);
        UpdateWindow(w[i]);
    }
}

/* 只把底部那 5 个控件标记为需要重绘，不强制立刻重画。
   循环里每次切模式都会走一遍 WM_DISPLAYCHANGE，用强制重画会闪。 */
static void invalidate_bottom_row(void)
{
    HWND w[5];
    int i;
    w[0] = g_lblScale; w[1] = g_cmbScale; w[2] = g_chkMulti;
    w[3] = g_chkEdid;  w[4] = g_chkFreezeCnt;
    for (i = 0; i < 5; i++)
        if (w[i] && IsWindowVisible(w[i])) InvalidateRect(w[i], NULL, FALSE);
}

static void force_repaint_all(HWND hwnd)
{
    if (!hwnd) return;
    RedrawWindow(hwnd, NULL, NULL,
                 RDW_INVALIDATE | RDW_ERASE | RDW_UPDATENOW | RDW_ALLCHILDREN);
}

static void list_selfcheck(void)
{
    /* 拖动过程中不要自愈重排：会和拖动抢着改尺寸，造成闪烁 */
    if (g_inSizeMove) return;

    /* 先看显示模式有没有变（循环切分辨率时每秒都在变）。
       这一段不受 g_looping 限制：分辨率一变，整窗必须重画一次，
       否则旧画面残留会叠在新画面上。 */
    if (g_mainWnd) {
        DEVMODEA dm;
        static DWORD lastW = 0, lastH = 0, lastF = 0;
        ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
        if (EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &dm)) {
            if (dm.dmPelsWidth != lastW || dm.dmPelsHeight != lastH ||
                dm.dmDisplayFrequency != lastF) {
                if (lastW) {            /* 第一次只记录，不重绘 */
                    /* 不做整窗重绘：只补底部那行 + 让状态行走它自己的原子重绘。
                       窗口被小分辨率裁过的情况由 g_needFullRepaint 统一处理。 */
                        if (!g_looping) repaint_bottom_row();   /* 循环中每秒强制重画会闪 */
                    if (g_needFullRepaint) {
                        RECT wa, wr; int aw = 0, ah = 0, ww = 0, wh = 0;
                        if (SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) {
                            aw = wa.right - wa.left; ah = wa.bottom - wa.top;
                        }
                        if (GetWindowRect(g_mainWnd, &wr)) {
                            ww = wr.right - wr.left; wh = wr.bottom - wr.top;
                        }
                        if (aw > 0 && ah > 0 && ww <= aw && wh <= ah) {
                            g_needFullRepaint = FALSE;
                            force_repaint_all(g_mainWnd);
                        }
                    }
                }
                lastW = dm.dmPelsWidth; lastH = dm.dmPelsHeight;
                lastF = dm.dmDisplayFrequency;
            }
        }
    }

    /* 先看客户区尺寸/DPI 有没有变过：变过就整窗重绘一次（确定性兜底） */
    if (g_mainWnd) {
        RECT cr;
        if (GetClientRect(g_mainWnd, &cr)) {
            int w = cr.right - cr.left, h = cr.bottom - cr.top;
            if (w < PX(CLI_W) - 2 || h < PX(CLI_H) - 2) {   /* 只有比设计尺寸还小才纠偏 */
                /* 窗口尺寸和布局 DPI 对不上：这正是“控件按 150% 画、却摆在 100% 坐标上”
                   那种错位的来源。立刻纠正窗口尺寸（内部会再整窗重排一次）。 */
                enforce_window_size(g_mainWnd);
                clamp_window(g_mainWnd);
                force_repaint_all(g_mainWnd);
                g_scW = -1;
            } else if (w != g_scW || h != g_scH || g_dpi != g_scDpi) {
                g_scW = w; g_scH = h; g_scDpi = g_dpi;
                InvalidateRect(g_mainWnd, NULL, FALSE);   /* 不强制同步重绘，避免闪 */
            }
        }
    }

    HDC dc;
    RECT rc;
    int cx, cy, i, hits = 0;
    if (!g_list || !g_mainWnd || g_looping) return;
    if (!IsWindowVisible(g_list)) return;
    if (g_tab && (int)SendMessage(g_tab, TCM_GETCURSEL, 0, 0) != 0) return;
    if (ListView_GetItemCount(g_list) <= 0) return;
    if (!GetClientRect(g_list, &rc)) return;
    if (rc.right - rc.left < 60 || rc.bottom - rc.top < 60) return;
    cx = (rc.right - rc.left) / 2;
    cy = (rc.bottom - rc.top) / 2;
    dc = GetDC(g_list);
    if (!dc) return;
    for (i = 0; i < 5; i++) {
        int y = cy + i * 9;
        if (y >= rc.bottom - 2) break;
        if (col_is_face(GetPixel(dc, cx, y))) hits++;
    }
    ReleaseDC(g_list, dc);
    if (hits >= 5) {                  /* 取样点全是底色 -> 这块没画 */
        InvalidateRect(g_list, NULL, TRUE);
        RedrawWindow(g_list, NULL, NULL,
                     RDW_INVALIDATE | RDW_ERASE | RDW_UPDATENOW | RDW_ALLCHILDREN);
        InvalidateRect(g_mainWnd, NULL, FALSE);
    }
}

static void fill_list(void)
{
    int i;
    g_rowSigValid = FALSE;          /* 重建列表：行指纹全部失效 */
    ListView_DeleteAllItems(g_list);
    for (i = 0; i < g_nmodes; i++) {
        LVITEM li; TCHAR buf[96];
        ZeroMemory(&li, sizeof(li));
        li.mask = LVIF_TEXT | LVIF_STATE;
        li.iItem = i; li.iSubItem = 0;
        /* 默认不勾选（首次点“全选”即全选，再点清空），避免误触“开始循环”就大面积切换 */
        li.state = INDEXTOSTATEIMAGEMASK(1);
        li.stateMask = LVIS_STATEIMAGEMASK;
        XSNPRINTF(buf, sizeof(buf) / sizeof(TCHAR),
                  _T("   %lu\u00d7%lu@%luHz"),
                  (unsigned long)g_modes[i].w,
                  (unsigned long)g_modes[i].h,
                  (unsigned long)g_modes[i].freq);
        li.pszText = buf;
        ListView_InsertItem(g_list, &li);
        ListView_SetItemText(g_list, i, 1,
            (LPTSTR)edid_src_short(edid_source(g_modes[i].w, g_modes[i].h,
                                               g_modes[i].freq)));
    }
    refresh_list_text();
    if (g_list) list_clamp_scroll();
}

static void fill_monitor_combo(void)
{
    int i, sel = 0;
    SendMessageW(g_combo, CB_RESETCONTENT, 0, 0);
    for (i = 0; i < g_tmonN; i++)
        SendMessageW(g_combo, CB_ADDSTRING, 0, (LPARAM)g_tmon[i].title);
    for (i = 0; i < g_tmonN; i++)
        if (g_tmon[i].primary) { sel = i; break; }
    g_tmonSel = sel;
    SendMessageW(g_combo, CB_SETCURSEL, sel, 0);
}

/* ==================================================================== */
/*  界面                                                                 */
/* ==================================================================== */

static void layout_tab_children(HWND hwnd);

/* 滚动位置夹紧：列表项数变少（或隐藏期间被重建）后，滚动位置可能停在内容之外，
   表现就是“整片空白、但数据还在”。这里把它拉回能看见内容的范围。 */
static void list_clamp_scroll(void)
{
    int n, top, per, want;
    if (!g_list) return;
    n = ListView_GetItemCount(g_list);
    if (n <= 0) return;
    top = (int)SendMessage(g_list, LVM_GETTOPINDEX, 0, 0);
    per = (int)SendMessage(g_list, LVM_GETCOUNTPERPAGE, 0, 0);
    if (per <= 0) per = 1;
    want = n - per;
    if (want < 0) want = 0;
    if (top > want) {
        ListView_EnsureVisible(g_list, want, FALSE);
        if ((int)SendMessage(g_list, LVM_GETTOPINDEX, 0, 0) > want)
            ListView_EnsureVisible(g_list, 0, FALSE);
    }
}

/* EDID 过滤勾选框：状态跟随 g_edidFilter，未读到 EDID 时置灰 */
/* HDR 按钮文字跟着状态走：开=“关闭HDR”，关=“开启HDR”，不支持=灰字 */
static void sync_hdr_button(void)
{
    if (!g_btnHdr) return;
    if (!g_ep.acValid) {
        SetWindowText(g_btnHdr, _T("HDR 未知"));
        EnableWindow(g_btnHdr, FALSE);
    } else if (!g_ep.acSupported) {
        SetWindowText(g_btnHdr, _T("HDR 不支持"));
        EnableWindow(g_btnHdr, FALSE);
    } else {
        /* 这里只能看 acEnabled。以前用 "acEnabled && acBits > 8"，
           那是 v7.9.7 给「备注」列防 ACM 误标用的规则；
           放到按钮上就变成：显示器不跟着切到 10bit 时，按钮永远显示「开启HDR」，
           点一次开、点一次关，文字却一直不变 —— 正是这个 bug。 */
        SetWindowText(g_btnHdr, g_ep.acEnabled ? _T("关闭HDR") : _T("开启HDR"));
        EnableWindow(g_btnHdr, g_looping ? FALSE : TRUE);
    }
}

static void sync_edid_checkbox(void)
{
    if (!g_chkEdid) return;
    SendMessage(g_chkEdid, BM_SETCHECK, g_edidFilter ? BST_CHECKED : BST_UNCHECKED, 0);
    /* 以前 EDID 读不到就禁用这个复选框：经典主题下禁用态的对勾又灰又淡，
       换显示器 / 开关 DSC 触发重枚举时，用户会以为"勾选被自动取消了"。
       现在始终可点（循环中除外），EDID 不可用时只影响过滤结果 + 状态栏提示。 */
    EnableWindow(g_chkEdid, g_looping ? FALSE : TRUE);
}

static void show_tab(int sel)
{
    int i;
    HWND t0[] = { g_list };
    HWND t1[] = { g_repEdit, g_btnRecheck, g_btnBase, g_btnDiff,
                  g_btnExpRep, g_btnExpHtml, g_btnExpEdid, g_btnHdr, g_btnExpLog };
    HWND t2[] = { g_helpEdit };
    for (i = 0; i < 1; i++) if (t0[i]) ShowWindow(t0[i], sel == 0 ? SW_SHOW : SW_HIDE);
    for (i = 0; i < 9; i++) if (t1[i]) ShowWindow(t1[i], sel == 1 ? SW_SHOW : SW_HIDE);
    for (i = 0; i < 1; i++) if (t2[i]) ShowWindow(t2[i], sel == 2 ? SW_SHOW : SW_HIDE);
    if (g_tab) SendMessage(g_tab, TCM_SETCURSEL, (WPARAM)sel, 0);

    /* 兜底：界面缩放 / 多屏这两个控件不属于任何选项卡，任何时候都该在最上层可见。
       之前出现过“切到别的选项卡再切回来，这行控件被列表盖住”的现象，
       这里统一：重摆列表高度 -> 把控件提到 Z 序最前 -> 重画列表。 */
    /* 底行两个控件：任何时候都保持可见、且压在选项卡之上 */
    if (g_lblScale) SetWindowPos(g_lblScale, HWND_TOP, 0, 0, 0, 0,
                                 SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
    if (g_cmbScale) SetWindowPos(g_cmbScale, HWND_TOP, 0, 0, 0, 0,
                                 SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
    if (g_chkMulti) SetWindowPos(g_chkMulti, HWND_TOP, 0, 0, 0, 0,
                                 SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
    /* 底部这行只属于“时序列表”页：EDID 检查/使用说明页里它压在报告按钮上 */
    if (g_lblScale) ShowWindow(g_lblScale, sel == 0 ? SW_SHOW : SW_HIDE);
    if (g_cmbScale) ShowWindow(g_cmbScale, sel == 0 ? SW_SHOW : SW_HIDE);
    if (g_chkMulti) ShowWindow(g_chkMulti, sel == 0 ? SW_SHOW : SW_HIDE);
    if (g_chkEdid)  ShowWindow(g_chkEdid,  sel == 0 ? SW_SHOW : SW_HIDE);
    if (g_chkFreezeCnt) ShowWindow(g_chkFreezeCnt, sel == 0 ? SW_SHOW : SW_HIDE);

    if (sel == 0 && g_list) {
        /* 只在列表尺寸和“选项卡显示区”不一致时才重摆。
           以前每次切页都无条件 MoveWindow，等于每次都在隐藏状态下重建列表，
           正是“切回来一片空白”的可疑来源。 */
        RECT rcList;
        int wantW = -1, wantH = -1;
        GetWindowRect(g_list, &rcList);
        if (g_tab) {
            RECT rcTab;
            GetWindowRect(g_tab, &rcTab);
            MapWindowPoints(NULL, g_mainWnd, (POINT *)&rcTab, 2);
            SendMessageW(g_tab, TCM_ADJUSTRECT, FALSE, (LPARAM)&rcTab);
            wantW = rcTab.right - rcTab.left;
            wantH = (rcTab.bottom - rcTab.top) - PX(22);
        }
        if (wantW > 0 && ((rcList.right - rcList.left) != wantW ||
                          (rcList.bottom - rcList.top) != wantH))
            layout_tab_children(g_mainWnd);
        /* 自愈：列表被清空但模式数据还在时，重新灌一遍 */
        if (ListView_GetItemCount(g_list) == 0 && g_allCount > 0) {
            if (g_nmodes == 0) apply_filter();
            if (g_nmodes > 0) fill_list();
        }
        list_clamp_scroll();
        repaint_bottom_row();
        /* 保证列表在选项卡之上（万一被选项卡盖住，显示出来的就是选项卡底色） */
        SetWindowPos(g_list, HWND_TOP, 0, 0, 0, 0,
                     SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        /* 同步重绘（含表头子窗口），确保回到列表页时一定画出来 */
        RedrawWindow(g_list, NULL, NULL,
                     RDW_INVALIDATE | RDW_ERASE | RDW_UPDATENOW | RDW_ALLCHILDREN);
        list_selfcheck();
    }
}

/* 把各选项卡内容摆放进选项卡的显示区 */
static void layout_tab_children(HWND hwnd)
{
    RECT rc; int cx, cy, cw, ch, listH, rowY;
    if (!g_tab) return;
    GetWindowRect(g_tab, &rc);
    MapWindowPoints(NULL, hwnd, (POINT *)&rc, 2);
    SendMessageW(g_tab, TCM_ADJUSTRECT, FALSE, (LPARAM)&rc);
    cx = rc.left; cy = rc.top; cw = rc.right - rc.left; ch = rc.bottom - rc.top;
    if (cw < PX(200)) cw = PX(200);
    if (ch < PX(80)) ch = PX(80);

    /* 底部那行控件要完整留在选项卡里：预留行的实际高度 + 一点间距 */
    listH = ch - PX(30);
    if (listH < PX(40)) listH = PX(40);
    MoveWindow(g_list, cx, cy, cw, listH, FALSE);
    /* 底部这一行以前是“每个控件各自 +1 / +2”，结果标签、下拉框、四个勾选框
       各差 1~3px，肉眼就是没对齐。这里改成统一算一条“文字基线中线”：
       下拉框按它自己的可视高度居中，复选框按 CHECKBOX 的实际高度居中，
       标签用 SS_CENTERIMAGE 直接居中 —— 三者的文字中线严格重合。 */
    rowY = cy + listH + PX(3);
    {
        int rowH  = PX(26);                    /* 这一行的名义高度 */
        int midY  = rowY + rowH / 2;           /* 所有控件共用的垂直中线 */
        int cbH   = check_box_height();        /* 复选框方块的真实高度 */
        int cmbH  = combo_field_height();
        int lblH  = PX(18);
        if (g_lblScale)
            MoveWindow(g_lblScale, cx, midY - lblH / 2, PX(56), lblH, FALSE);
        if (g_cmbScale) {
            /* 下拉框的高度由系统按字体算最小值决定（这里给 25px，combo_field_height()
               算出来是 18），所以“按估算高度居中”会偏 3~4px。先摆一次让系统把
               真实高度定下来，再按真实高度重摆，中线才能和标签/复选框严格重合。 */
            RECT rcC;
            int hC;
            MoveWindow(g_cmbScale, cx + PX(58), midY - cmbH / 2, PX(90), PX(240), FALSE);
            hC = cmbH;
            if (GetWindowRect(g_cmbScale, &rcC) && (rcC.bottom - rcC.top) > 0)
                hC = rcC.bottom - rcC.top;
            /* 与第一/二行同理：下拉框内的文字比同中线的标签低 1px，
               往上提 1px 让「界面缩放:」与「跟随系统」的文字压在同一条线上。 */
            MoveWindow(g_cmbScale, cx + PX(58), midY - hC / 2 - PX(1), PX(90), PX(240), FALSE);
        }
        if (g_chkMulti)
            MoveWindow(g_chkMulti, cx + PX(154), midY - cbH / 2, PX(70), cbH, FALSE);
        if (g_chkEdid)
            MoveWindow(g_chkEdid, cx + PX(228), midY - cbH / 2, PX(68), cbH, FALSE);
        if (g_chkFreezeCnt)
            MoveWindow(g_chkFreezeCnt, cx + PX(300), midY - cbH / 2, PX(64), cbH, FALSE);
    }

    MoveWindow(g_repEdit, cx, cy, cw, ch - PX(30), FALSE);
    rowY = cy + ch - PX(26);
    /* 8 个按钮塞进 568px 的页内宽度：64 宽 + 4 间隔 = 540，留出余量 */
    MoveWindow(g_btnRecheck, cx, rowY, PX(64), PX(24), FALSE);
    MoveWindow(g_btnBase, cx + PX(68), rowY, PX(64), PX(24), FALSE);
    MoveWindow(g_btnDiff, cx + PX(136), rowY, PX(64), PX(24), FALSE);
    MoveWindow(g_btnExpRep, cx + PX(204), rowY, PX(64), PX(24), FALSE);
    MoveWindow(g_btnExpHtml, cx + PX(272), rowY, PX(64), PX(24), FALSE);
    MoveWindow(g_btnExpEdid, cx + PX(340), rowY, PX(64), PX(24), FALSE);
    if (g_btnHdr)    MoveWindow(g_btnHdr,    cx + PX(408), rowY, PX(64), PX(24), FALSE);
    if (g_btnExpLog) MoveWindow(g_btnExpLog, cx + PX(476), rowY, PX(64), PX(24), FALSE);

    MoveWindow(g_helpEdit, cx, cy, cw, ch, FALSE);
}

/* 列宽：始终按当前布局 DPI 换算；总宽超出列表可视区就按比例压缩，
   保证“覆盖 / 备注”这些列不会被切掉（错位最直观的一种表现）。
   以前列宽只在 create_ui() 里算一次，布局 DPI 变了就再也没跟着变。 */
static void list_columns_fit(void)
{
    /* 设计宽度按“实测文字宽度 + ListView 复选框缩进(约 33px) + 右留白”定的，
       保证最长的一条 “▶ 1920×1080@1000Hz 10b” 也不出现省略号。合计正好 547
       （= 列表外框 568 − 2 − 滚动条 19），所以 100% 下永远不会被压缩。 */
    static const int design[4] = { 200, 66, 48, 233 };
    int want[4], sum = 0, avail, used, i;
    RECT rc;
    if (!g_list) return;
    for (i = 0; i < 4; i++) { want[i] = PX(design[i]); sum += want[i]; }
    /* 用“列表窗口外框宽度”来算，而不是客户区：
       客户区在有滚动条时会窄 17px，用它会导到“滚动条一出现/消失列宽就变”。
       外框宽度只跟窗口大小有关，再固定扣掉滚动条宽度，列宽就稳定了。 */
    if (!GetWindowRect(g_list, &rc)) return;
    avail = (rc.right - rc.left) - PX(2) - (GetSystemMetrics(SM_CXVSCROLL) + 2);
    if (avail < PX(120)) avail = PX(120);
    if (sum > avail && sum > 0) {
        used = 0;
        for (i = 0; i < 3; i++) {
            want[i] = MulDiv(want[i], avail, sum);
            if (want[i] < PX(24)) want[i] = PX(24);
            used += want[i];
        }
        want[3] = avail - used;                    /* 最后一列吃掉余量 */
        if (want[3] < PX(24)) want[3] = PX(24);
    }
    for (i = 0; i < 4; i++) ListView_SetColumnWidth(g_list, i, want[i]);
}

/* 刚好能放下当前全部模式的最大窗口尺寸（含边框）。
   客户区宽 = 设计宽；高 = 列表正好放满所有行（不出现滚动条、也不留空白行）。 */
/* 客户区最多能容纳多大的布局 DPI（600×396 的设计按它等比放进去） */
static UINT dpi_fit_for_client(int cw, int ch)
{
    UINT d1, d2, d;
    if (cw <= 0 || ch <= 0) return 96;
    d1 = (UINT)((long)cw * 96 / CLI_W);
    d2 = (UINT)((long)ch * 96 / CLI_H);
    d = (d1 < d2) ? d1 : d2;
    if (d < 60) d = 60;
    if (d > 400) d = 400;
    return d;
}


/* 刚好能放下全部模式的最大窗口尺寸（含边框）。 */
static void content_max_window_size(HWND hwnd, int *pw, int *ph)
{
    UINT d = get_window_dpi(hwnd);
    int rows = 0, rowH = 0, hdrH = 0, dw = 0, dh = 0;
    RECT rc;
    if (!hwnd) hwnd = g_mainWnd;
    if (!d) d = 96;
    window_size_for_layout(hwnd, &dw, &dh);
    *pw = dw; *ph = dh;
    if (g_list) {
        RECT ir, lr, cr, hrc;
        rows = (int)ListView_GetItemCount(g_list);
        if (rows > 0) {
            ZeroMemory(&ir, sizeof(ir));
            ir.left = LVIR_BOUNDS;
            if (ListView_GetItemRect(g_list, 0, &ir, LVIR_BOUNDS))
                rowH = ir.bottom - ir.top;
        }
        {
            HWND hdr = (HWND)SendMessageW(g_list, LVM_GETHEADER, 0, 0);
            if (hdr && GetWindowRect(hdr, &hrc)) hdrH = hrc.bottom - hrc.top;
        }
        if (rowH > 0 && hdrH > 0 && rows > 0 &&
            GetClientRect(g_list, &lr) && GetClientRect(hwnd, &cr) &&
            (lr.bottom - lr.top) > 0) {
            int extra = (cr.bottom - cr.top) - (lr.bottom - lr.top);
            int needClient = extra + hdrH + rows * rowH;
            rc.left = rc.top = 0;
            rc.right = PX(CLI_W);
            rc.bottom = needClient;
            adjust_window_rect_dpi(&rc, WIN_STYLE, FALSE, d);
            *pw = rc.right - rc.left;
            *ph = rc.bottom - rc.top;
        }
    }
    if (*pw < dw) *pw = dw;
    if (*ph < dh) *ph = dh;
}

/* 按当前客户区和 g_dpi 把所有控件绝对重摆一遍 —— 这是“错位”的根治点。
   以前控件坐标只在 create_ui() 里算一次，窗口一旦被系统（切分辨率、DPI 变化、
   缩放进出、外力）改了尺寸，控件就永远停在旧位置，而且不会自愈。
   本函数幂等：尺寸和 DPI 都没变时直接返回，可以在各个消息里放心重复调用。 */
/* 下拉框的可视高度由字体决定（不是我们设的 240），
   同一行的控件必须按它来垂直居中，否则一行里会高低不齐。 */
static int combo_field_height(void)
{
    int h = 0;
    if (g_combo) h = (int)SendMessageW(g_combo, CB_GETITEMHEIGHT, (WPARAM)-1, 0);
    if (h <= 0) h = PX(26);
    if (h < PX(18)) h = PX(18);
    return h;
}

/* 复选框控件的真实高度：BS_AUTOCHECKBOX 的高度决定方块画在哪一行。
   用固定 18 时，方块在 18 里居中、文字也跟着，但和同一行 22~26 高的
   标签/下拉框一对比，中线就差 1~2px —— 底部那一行“没对齐”就是这么来的。
   这里按字体行高 + 一点余量算，和标签/下拉框的文字中线一致。 */
/* 取控件的真实窗口高度（GetWindowRect 实测）。
   下拉框的“行高”CB_GETITEMHEIGHT 只有 19px，而控件本身是 25px ——
   用行高当高度去摆标签，两者都顶对齐时文字基线就差 3px，
   这就是用户看到的“两行没在同一个水平线上”。 */
static int ctrl_real_h(HWND w, int fallback)
{
    RECT r;
    if (w && GetWindowRect(w, &r) && (r.bottom - r.top) > 0) return r.bottom - r.top;
    return fallback;
}

static int check_box_height(void)
{
    int h = PX(20);
    if (h < PX(18)) h = PX(18);
    return h;
}

static void layout_all(HWND hwnd)
{
    RECT cr; int cw, ch;
    if (!hwnd || !g_list || !g_tab || g_inLayout) return;
    if (!GetClientRect(hwnd, &cr)) return;
    cw = cr.right - cr.left; ch = cr.bottom - cr.top;
    if (cw <= 0 || ch <= 0) return;
    if (cw == g_lastCliW && ch == g_lastCliH && g_dpi == g_lastDpi) return;

    /* 客户区放不下当前比例的界面（比如低分辨率、或循环起停时窗口被缩过）：
       先把布局比例降下来重建，再排。以前这里是直接排 —— tab 高度被夹到下限，
       列表和底部那行就叠在一起（低分辨率错位就是这么来的）。 */
    {
        UINT want = compute_layout_dpi(g_sysDpi);      /* 用户/系统期望的比例 */
        UINT fit  = dpi_fit_for_client(cw, ch);        /* 客户区能容纳的上限 */
        UINT nd   = (want < fit) ? want : fit;
        if (nd < 60) nd = 60;
        /* 双向纠正：窗口被挤小 → 降比例；窗口变大 → 把比例调回期望值。
           以前只会降不会升，一旦降下来就永远停在小的档位（“设任何缩放都像 100%”）。 */
        if (nd + 2 < g_dpi || nd > g_dpi + 2) {
            g_dpi = nd;
            g_lastCliW = -1; g_lastCliH = -1; g_lastDpi = 0;
            rebuild_ui(hwnd);          /* 内部会重新调 layout_all */
            return;
        }
    }

    g_inLayout = TRUE;
    SendMessage(hwnd, WM_SETREDRAW, FALSE, 0);     /* 摆完之前一帧都不画 */

    /* ---- 第一行：显示器 + 重新读取 ----
       以前标签高度取 combo_field_height()（下拉框行高 19px），下拉框自己是 25px，
       两者都顶对齐 → 文字基线差 3px。现在先量下拉框真实高度，算出这一行的
       中线 midY，每个控件按自己的真实高度摆到 midY 上，文字严格同一条水平线。 */
    {
        int fh  = ctrl_real_h(g_combo, PX(25));
        /* 文字基线补偿：下拉框内部还有 1px 的编辑区偏移，实测同一中线摆放时
           标签/按钮的文字比下拉框高 1~1.5px。按 DPI 比例补 1px，
           让三者文字严格压在一条线上（100% 下实测中心差 ≤0.5px）。 */
        int txtFix = PX(1);
        int midY1 = PX(6)  + fh / 2 + txtFix;
        int midY2 = PX(38) + fh / 2 + txtFix;
        int lblH = PX(18);
        int btnH = PX(24);
        int edH  = PX(24);
        /* 标签高度取下拉框真实高度并 SS_CENTERIMAGE 居中：这样标签的“居中参考框”
           和下拉框完全重合，再叠加 txtFix，三者的文字中线就一致了。 */
        int lblBoxH = fh;

        if (g_lblMon)     MoveWindow(g_lblMon,     PX(12),  midY1 - lblBoxH / 2, PX(44),  lblBoxH, FALSE);
        if (g_combo)      MoveWindow(g_combo,      PX(58),  PX(6)  + fh / 2 - fh / 2, PX(378), PX(240), FALSE);
        if (g_btnRefresh) MoveWindow(g_btnRefresh, PX(444), midY1 - btnH / 2, PX(144), btnH, FALSE);

        /* ---- 第二行：循环策略 / 间隔 / 测试画面 ---- */
        if (g_lblStrat) MoveWindow(g_lblStrat, PX(12),  midY2 - lblBoxH / 2, PX(58),  lblBoxH, FALSE);
        if (g_cmbStrat) MoveWindow(g_cmbStrat, PX(72),  PX(38) + fh / 2 - fh / 2, PX(142), PX(240), FALSE);
        if (g_lblInt)   MoveWindow(g_lblInt,   PX(222), midY2 - lblBoxH / 2, PX(56),  lblBoxH, FALSE);
        if (g_edit)     MoveWindow(g_edit,     PX(282), midY2 - edH  / 2, PX(40),  edH, FALSE);
        if (g_lblPat)   MoveWindow(g_lblPat,   PX(330), midY2 - lblBoxH / 2, PX(58),  lblBoxH, FALSE);
        if (g_cmbPat)   MoveWindow(g_cmbPat,   PX(390), PX(38) + fh / 2 - fh / 2, PX(198), PX(240), FALSE);
    }

    /* ---- 第三行：操作按钮 ---- */
    if (g_btnLoop)  MoveWindow(g_btnLoop,  PX(12),  PX(68), PX(100), PX(26), FALSE);
    if (g_btnPause) MoveWindow(g_btnPause, PX(116), PX(68), PX(88),  PX(26), FALSE);
    if (g_btnBreak) MoveWindow(g_btnBreak, PX(208), PX(68), PX(108), PX(26), FALSE);
    if (g_btnAll)   MoveWindow(g_btnAll,   PX(320), PX(68), PX(80),  PX(26), FALSE);
    if (g_btnSelHi) MoveWindow(g_btnSelHi, PX(404), PX(68), PX(84),  PX(26), FALSE);
    if (g_btnReset) MoveWindow(g_btnReset, PX(492), PX(68), PX(96),  PX(26), FALSE);

    /* ---- 选项卡 + 页内控件：宽高都填满剩余空间（拉伸时列表跟着变大） ---- */
    if (g_tab) {
        int tabW = cw - PX(24);
        int tabH = ch - PX(100) - status_band_h();
        if (tabW < PX(360)) tabW = PX(360);
        if (tabH < PX(150)) tabH = PX(150);
        MoveWindow(g_tab, PX(12), PX(100), tabW, tabH, FALSE);
    }
    layout_tab_children(hwnd);

    /* ---- 底部三行状态 ---- */

    list_columns_fit();

    g_lastCliW = cw; g_lastCliH = ch; g_lastDpi = g_dpi;
    g_inLayout = FALSE;
    /* 全部摆好之后整窗（含子控件）一次性重画：中间过程不刷新，
       切分辨率时就看不到“先擦掉、再一个个补画”的闪烁 */
    SendMessage(hwnd, WM_SETREDRAW, TRUE, 0);
    if (g_looping) {
        /* 循环中（切分辨率会频繁触发重排）：不擦底、不强制同步刷新，
           否则相机会看到整片闪一下；底部行也只标记无效化。 */
        RedrawWindow(hwnd, NULL, NULL, RDW_INVALIDATE | RDW_ALLCHILDREN | RDW_NOERASE);
        InvalidateRect(hwnd, NULL, FALSE);
        invalidate_bottom_row();
        return;
    }
    if (g_inSizeMove) {
        /* 拖动中：只标记重绘，不擦底、不强制同步刷新。
           否则每挪一个像素就“整窗擦成底色 → 再逐个画回来”，看着就是闪；
           同步刷还会把消息队列堵住，拖起来发滞、甚至像拉不动。 */
        RedrawWindow(hwnd, NULL, NULL, RDW_INVALIDATE | RDW_ALLCHILDREN | RDW_NOERASE);
        InvalidateRect(hwnd, NULL, FALSE);
        return;
    }
    RedrawWindow(hwnd, NULL, NULL,
                 RDW_INVALIDATE | RDW_ALLCHILDREN | RDW_ERASE | RDW_UPDATENOW);
    repaint_bottom_row();
}

/* ---- 界面缩放：下拉框选项 <-> 百分比 ---- */
static const int g_scaleSteps[] = { 0, 100, 125, 150, 175, 200, 250 };
#define SCALE_N ((int)(sizeof(g_scaleSteps) / sizeof(g_scaleSteps[0])))
static int scale_sel_of(int pct) { int i; for (i = 0; i < SCALE_N; i++) if (g_scaleSteps[i] == pct) return i; return 0; }
static int scale_pct_of(int sel) { return (sel >= 0 && sel < SCALE_N) ? g_scaleSteps[sel] : 0; }

/* ---- 设置记忆：间隔 / 策略 / 测试画面 / 缩放 / 冻结（HKCU\Software\AutoTiming32） ---- */
/* ---- 设置记忆：间隔 / 策略 / 测试画面 / 缩放 / 冻结 ----
   存成 exe 同目录的 settings.ini（和 rules.json / edid_baseline.bin 一个套路），
   不写注册表，方便整包拷贝、也方便直接看。 */
/* exe 同目录能不能写：U 盘只读、Program Files、网络盘都会失败。
   以前失败就直接 return，用户改的设置下次启动全丢，而且一句提示都没有。
   现在探测一次，写不了就回落到 %APPDATA%\AutoTiming32\。 */
static int  g_cfgRo = -1;            /* -1=未探测 0=可写 1=只读 */
static TCHAR g_cfgDir[MAX_PATH] = _T("");

static void config_dir(TCHAR *out, int cch)
{
    TCHAR exe[MAX_PATH], dir[MAX_PATH], probe[MAX_PATH];
    if (g_cfgDir[0]) { XSNPRINTF(out, cch, _T("%s"), g_cfgDir); return; }
    dir[0] = 0;
    if (GetModuleFileName(NULL, exe, MAX_PATH)) {
        TCHAR *slash = _tcsrchr(exe, _T('\\'));
        if (slash) { *(slash + 1) = 0; _tcscpy(dir, exe); }
    }
    if (dir[0] && g_cfgRo < 0) {
        HANDLE h;
        XSNPRINTF(probe, MAX_PATH, _T("%s~at32_probe.tmp"), dir);
        h = CreateFileW(probe, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS,
                        FILE_ATTRIBUTE_TEMPORARY | FILE_FLAG_DELETE_ON_CLOSE, NULL);
        if (h == INVALID_HANDLE_VALUE) {
            g_cfgRo = 1;
        } else {
            CloseHandle(h);
            g_cfgRo = 0;
        }
    }
    if (g_cfgRo == 1) {
        TCHAR app[MAX_PATH];
        if (GetEnvironmentVariableW(L"APPDATA", app, MAX_PATH) > 0) {
            XSNPRINTF(dir, MAX_PATH, _T("%s\\AutoTiming32\\"), app);
            CreateDirectoryW(dir, NULL);
        }
    }
    if (!dir[0]) _tcscpy(dir, _T(".\\"));
    _tcscpy(g_cfgDir, dir);
    XSNPRINTF(out, cch, _T("%s"), g_cfgDir);
}

static void settings_path(TCHAR *out, int cch)
{
    TCHAR dir[MAX_PATH];
    config_dir(dir, MAX_PATH);
    XSNPRINTF(out, cch, _T("%ssettings.ini"), dir);
}

static void settings_save(void);      /* settings_load 里的迁移要用 */

/* 未处理异常：把异常码、地址、出错模块写到 exe 同目录的 crash.log。
   现场一旦崩溃，这个文件就是唯一的线索（尤其是别人的 AMD 机器）。 */
static LONG WINAPI crash_filter(EXCEPTION_POINTERS *ep)
{
    TCHAR path[MAX_PATH], line[512];
    char modName[MAX_PATH] = "";
    HANDLE hf; DWORD wr = 0;
    DWORD code = 0, addr = 0;
    HMODULE hmod = NULL;

    if (ep && ep->ExceptionRecord) {
        code = ep->ExceptionRecord->ExceptionCode;
        addr = (DWORD)(DWORD_PTR)ep->ExceptionRecord->ExceptionAddress;
    }
    if (addr) {
        if (GetModuleHandleExW(GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS
                               | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
                               (LPCWSTR)(DWORD_PTR)addr, &hmod) && hmod)
            GetModuleFileNameA(hmod, modName, sizeof(modName));
    }
    settings_path(path, MAX_PATH);
    {
        TCHAR *slash = _tcsrchr(path, _T('\\'));
        if (slash) _tcscpy(slash + 1, _T("crash.log"));
    }
    XSNPRINTF(line, sizeof(line) / sizeof(TCHAR),
              _T("code=0x%08lX addr=0x%08lX module=%hs\r\n"),
              (unsigned long)code, (unsigned long)addr, modName[0] ? modName : "?");
    hf = CreateFileW(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf != INVALID_HANDLE_VALUE) {
        char out[600];
        int n = WideCharToMultiByte(CP_ACP, 0, line, -1, out, sizeof(out) - 1, NULL, NULL);
        if (n > 0) WriteFile(hf, out, (DWORD)(n - 1), &wr, NULL);
        CloseHandle(hf);
    }
    return EXCEPTION_EXECUTE_HANDLER;
}

static void settings_load(void)
{
    TCHAR path[MAX_PATH];
    char buf[2048];
    HANDLE hf; DWORD rd = 0;
    char *line, *next;
    BOOL hasVer = FALSE;

    settings_path(path, MAX_PATH);
    hf = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
                     FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) return;
    if (!ReadFile(hf, buf, sizeof(buf) - 1, &rd, NULL)) rd = 0;
    CloseHandle(hf);
    buf[rd] = 0;

    for (line = buf; line && *line; line = next) {
        char *eq;
        next = strchr(line, '\n');
        if (next) *next++ = 0;
        eq = strchr(line, '=');
        if (!eq) continue;
        *eq++ = 0;
        while (*line == ' ' || *line == '\t') line++;
        {
            int v = atoi(eq);
            if (_stricmp(line, "monitor") == 0) {
                strncpy(g_lastMonId, eq, sizeof(g_lastMonId) - 1);
                g_lastMonId[sizeof(g_lastMonId) - 1] = 0;
            } else if (_stricmp(line, "ver") == 0) hasVer = TRUE;
            else if (_stricmp(line, "interval") == 0 && v >= 1 && v <= 99)  g_timerSec = v;
            else if (_stricmp(line, "strategy") == 0 && v >= 0 && v <= 3) g_strategy = v;
            else if (_stricmp(line, "pattern") == 0 && v >= 0 && v <= 6)  g_patMode = v;
            else if (_stricmp(line, "scalepct") == 0 && v >= 0 && v <= 400) g_scalePct = v;
            else if (_stricmp(line, "multi") == 0) g_multiAll = (v != 0);
            else if (_stricmp(line, "edidfilter") == 0) g_edidFilter = (v != 0);
            else if (_stricmp(line, "freezecount") == 0) g_freezeCounters = (v != 0);
            else if (_strnicmp(line, "restore=", 8) == 0) {
                DWORD rw = 0, rh = 0, rf = 0, rb = 32;
                if (sscanf(line + 8, "%lu,%lu,%lu,%lu", &rw, &rh, &rf, &rb) == 4 && rw && rh) {
                    g_restorePending = TRUE;
                    g_restoreW = rw; g_restoreH = rh; g_restoreF = rf; g_restoreBpp = rb;
                }
            }
        }
    }

    /* 老版本（没有 ver 字段）写的 ini：间隔若还是旧默认 10，按“用户没改过”处理，
       升级到新默认 7；随后补写 ver，避免每次都迁移。 */
    if (!hasVer) {
        if (g_timerSec == 10) g_timerSec = 7;
        settings_save();
    }
}

static void settings_save(void)
{
    TCHAR path[MAX_PATH];
    char buf[1024];
    HANDLE hf; DWORD wr = 0;
    int len;
    char mon[260];

    if (g_edit) {                      /* 间隔框里可能是刚改还没用的值，一并存下来 */
        TCHAR b[8];
        if (GetWindowText(g_edit, b, 8) > 0) {
            int t = _ttoi(b);
            if (t >= 1 && t <= 99) g_timerSec = t;
        }
    }
    /* 记下当前选中的显示器（多屏时省得每次重启都重选） */
    mon[0] = 0;
    if (g_tmonSel >= 0 && g_tmonSel < g_tmonN) {
        const char *id = g_tmon[g_tmonSel].instId[0] ? g_tmon[g_tmonSel].instId
                                                     : g_tmon[g_tmonSel].monId;
        if (id) { strncpy(mon, id, sizeof(mon) - 1); mon[sizeof(mon) - 1] = 0; }
    }
    settings_path(path, MAX_PATH);
    len = _snprintf(buf, sizeof(buf) - 1,
                    "ver=1\ninterval=%d\nstrategy=%d\npattern=%d\nscalepct=%d\nmulti=%d\nedidfilter=%d\nfreezecount=%d\n",
                    g_timerSec, g_strategy, g_patMode, g_scalePct, g_multiAll ? 1 : 0, g_edidFilter ? 1 : 0,
                    g_freezeCounters ? 1 : 0);
    if (len < 0 || len > (int)sizeof(buf) - 2) len = 0;   /* 截断保护：绝不越界 */
    {
        int r2 = _snprintf(buf + len, sizeof(buf) - 1 - len, "monitor=%s\n", mon);
        if (r2 > 0) len += r2;
        if (len > (int)sizeof(buf) - 1) len = (int)sizeof(buf) - 1;
    }
    /* 异常结束标记：只有循环中才存在。正常停止会把它清掉。 */
    if (g_restorePending && len < (int)sizeof(buf) - 64) {
        int r3 = _snprintf(buf + len, sizeof(buf) - 1 - len, "restore=%lu,%lu,%lu,%lu\n",
                           (unsigned long)g_restoreW, (unsigned long)g_restoreH,
                           (unsigned long)g_restoreF, (unsigned long)g_restoreBpp);
        if (r3 > 0) len += r3;
        if (len > (int)sizeof(buf) - 1) len = (int)sizeof(buf) - 1;
    }
    if (len < 0) len = 0;
    buf[len] = 0;
    hf = CreateFileW(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) return;
    WriteFile(hf, buf, (DWORD)len, &wr, NULL);
    CloseHandle(hf);
    g_settingsDirty = FALSE;
}

/* 帮助文本的“排版后”版本：加标题、每个【小节】前留空行 */
static TCHAR  g_helpPretty[40000];
static void build_help_pretty(void)
{
    const TCHAR *p = g_helpText;
    TCHAR *q = g_helpPretty;
    TCHAR *end = g_helpPretty + 39000;
    _tcscpy(q, _T("\u4f7f\u7528\u8bf4\u660e\r\n\u2014\u2014\u2014\u2014\u2014\u2014\u2014\u2014\u2014\u2014\u2014\u2014\u2014\u2014\r\n\r\n"));
    q += _tcslen(q);
    while (*p && q < end) {
        if (*p == (TCHAR)0x3010 && p > g_helpText && p[-1] == (TCHAR)10 && q > g_helpPretty + 4) {
            *q++ = _T('\r'); *q++ = (TCHAR)10;
        }
        *q++ = *p++;
    }
    *q = 0;
}


static void create_ui(HWND hwnd)
{
    HINSTANCE hInst = (HINSTANCE)GetWindowLongPtr(hwnd, GWLP_HINSTANCE);
    HFONT font, fontBold, mono; HWND lbl;

    if (!g_uiFont) g_uiFont = make_ui_font(g_dpi);
    if (!g_uiFontBold) g_uiFontBold = make_ui_font_bold(g_dpi);
    if (!g_monoFont) g_monoFont = make_mono_font(g_dpi);
    font = g_uiFont;
    fontBold = g_uiFontBold;
    mono = g_monoFont;

    /* ---- 第一行：显示器 + 重新读取 ---- */
    lbl = CreateWindow(_T("STATIC"), _T("显示器:"), WS_CHILD | WS_VISIBLE | SS_CENTERIMAGE,
                       PX(12), PX(12), PX(44), PX(18), hwnd, NULL, hInst, NULL);
    SendMessage(lbl, WM_SETFONT, (WPARAM)font, TRUE);
    g_lblMon = lbl;

    g_combo = CreateWindow(_T("COMBOBOX"), NULL,
                           WS_CHILD | WS_VISIBLE | WS_VSCROLL | CBS_DROPDOWNLIST
                           | CBS_HASSTRINGS | WS_TABSTOP,
                           PX(58), PX(6), PX(378), PX(240), hwnd, (HMENU)10, hInst, NULL);
    SendMessage(g_combo, WM_SETFONT, (WPARAM)font, TRUE);

    g_btnRefresh = CreateWindow(_T("BUTTON"), _T("重新读取EDID(&R)"),
                                WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                                PX(444), PX(6), PX(144), PX(24), hwnd, (HMENU)6, hInst, NULL);
    SendMessage(g_btnRefresh, WM_SETFONT, (WPARAM)font, TRUE);

    /* ---- 第二行：循环策略 / 间隔 / 测试画面 ---- */
    lbl = CreateWindow(_T("STATIC"), _T("循环策略:"), WS_CHILD | WS_VISIBLE | SS_CENTERIMAGE,
                       PX(12), PX(44), PX(58), PX(18), hwnd, NULL, hInst, NULL);
    SendMessage(lbl, WM_SETFONT, (WPARAM)font, TRUE);
    g_lblStrat = lbl;

    g_cmbStrat = CreateWindow(_T("COMBOBOX"), NULL,
                              WS_CHILD | WS_VISIBLE | WS_VSCROLL | CBS_DROPDOWNLIST
                              | CBS_HASSTRINGS | WS_TABSTOP,
                              PX(72), PX(38), PX(142), PX(240), hwnd, (HMENU)12, hInst, NULL);
    SendMessage(g_cmbStrat, WM_SETFONT, (WPARAM)font, TRUE);
    SendMessageW(g_cmbStrat, CB_ADDSTRING, 0, (LPARAM)L"顺序（1→n 循环）");
    SendMessageW(g_cmbStrat, CB_ADDSTRING, 0, (LPARAM)L"随机打乱（每轮重新洗牌）");
    SendMessageW(g_cmbStrat, CB_ADDSTRING, 0, (LPARAM)L"往返 ping-pong（1→n→1）");
    SendMessageW(g_cmbStrat, CB_ADDSTRING, 0, (LPARAM)L"极限高刷重点轰炸（80% 切高刷）");
    SendMessage(g_cmbStrat, CB_SETCURSEL, (WPARAM)g_strategy, 0);

    lbl = CreateWindow(_T("STATIC"), _T("间隔(秒):"), WS_CHILD | WS_VISIBLE | SS_CENTERIMAGE,
                       PX(222), PX(44), PX(56), PX(18), hwnd, NULL, hInst, NULL);
    SendMessage(lbl, WM_SETFONT, (WPARAM)font, TRUE);
    g_lblInt = lbl;

    {
        TCHAR secbuf[8];
        XSNPRINTF(secbuf, sizeof(secbuf) / sizeof(TCHAR), _T("%d"), g_timerSec);
        g_edit = CreateWindow(_T("EDIT"), secbuf,
                          WS_CHILD | WS_VISIBLE | WS_BORDER | ES_NUMBER | ES_CENTER
                          | WS_TABSTOP,
                          PX(280), PX(38), PX(40), PX(24), hwnd, (HMENU)4, hInst, NULL);
        SendMessage(g_edit, WM_SETFONT, (WPARAM)font, TRUE);
        SendMessage(g_edit, EM_SETLIMITTEXT, 2, 0);
    }

    lbl = CreateWindow(_T("STATIC"), _T("测试画面:"), WS_CHILD | WS_VISIBLE | SS_CENTERIMAGE,
                       PX(330), PX(44), PX(58), PX(18), hwnd, NULL, hInst, NULL);
    SendMessage(lbl, WM_SETFONT, (WPARAM)font, TRUE);
    g_lblPat = lbl;

    g_cmbPat = CreateWindow(_T("COMBOBOX"), NULL,
                            WS_CHILD | WS_VISIBLE | WS_VSCROLL | CBS_DROPDOWNLIST
                            | CBS_HASSTRINGS | WS_TABSTOP,
                            PX(390), PX(38), PX(198), PX(240), hwnd, (HMENU)13, hInst, NULL);
    SendMessage(g_cmbPat, WM_SETFONT, (WPARAM)font, TRUE);
    SendMessageW(g_cmbPat, CB_ADDSTRING, 0, (LPARAM)L"关闭（不显示全屏画面）");
    SendMessageW(g_cmbPat, CB_ADDSTRING, 0, (LPARAM)L"纯色循环（红绿蓝白黑）");
    SendMessageW(g_cmbPat, CB_ADDSTRING, 0, (LPARAM)L"灰阶（渐变+阶梯+黑阶）");
    SendMessageW(g_cmbPat, CB_ADDSTRING, 0, (LPARAM)L"棋盘格（1/2/8/32 像素）");
    SendMessageW(g_cmbPat, CB_ADDSTRING, 0, (LPARAM)L"综合循环（纯色+灰阶+棋盘）");
    SendMessageW(g_cmbPat, CB_ADDSTRING, 0, (LPARAM)L"单像素棋盘（DSC 伪影）");
    SendMessageW(g_cmbPat, CB_ADDSTRING, 0, (LPARAM)L"细纹渐变（色带/DSC）");
    SendMessage(g_cmbPat, CB_SETCURSEL, (WPARAM)g_patMode, 0);

    /* ---- 第三行：操作按钮 ---- */
    g_btnLoop = CreateWindow(_T("BUTTON"), _T("开始循环(&L)"),
                             WS_CHILD | WS_VISIBLE | BS_DEFPUSHBUTTON | WS_TABSTOP,
                             PX(12), PX(68), PX(104), PX(26), hwnd, (HMENU)2, hInst, NULL);
    /* 主按钮加粗：一排 6 个按钮里要有一眼能认出“先点这个”的层次 */
    SendMessage(g_btnLoop, WM_SETFONT, (WPARAM)fontBold, TRUE);

    g_btnPause = CreateWindow(_T("BUTTON"), _T("暂停(&P)"),
                              WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP | WS_DISABLED,
                              PX(116), PX(68), PX(88), PX(26), hwnd, (HMENU)61, hInst, NULL);
    SendMessage(g_btnPause, WM_SETFONT, (WPARAM)font, TRUE);

    g_btnBreak = CreateWindow(_T("BUTTON"), _T("停止并恢复(&B)"),
                              WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP | WS_DISABLED,
                              PX(124), PX(68), PX(112), PX(26), hwnd, (HMENU)3, hInst, NULL);
    SendMessage(g_btnBreak, WM_SETFONT, (WPARAM)font, TRUE);

    g_btnAll = CreateWindow(_T("BUTTON"), _T("全选(&A)"),
                            WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                            PX(244), PX(68), PX(96), PX(26), hwnd, (HMENU)7, hInst, NULL);
    SendMessage(g_btnAll, WM_SETFONT, (WPARAM)font, TRUE);

    g_btnSelHi = CreateWindow(_T("BUTTON"), _T("仅选高刷"),
                              WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                              PX(348), PX(68), PX(92), PX(26), hwnd, (HMENU)15, hInst, NULL);
    SendMessage(g_btnSelHi, WM_SETFONT, (WPARAM)font, TRUE);

    g_btnReset = CreateWindow(_T("BUTTON"), _T("重置统计"),
                              WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                              PX(448), PX(68), PX(140), PX(26), hwnd, (HMENU)14, hInst, NULL);
    SendMessage(g_btnReset, WM_SETFONT, (WPARAM)font, TRUE);

    /* ---- 选项卡 ---- */
    g_tab = CreateWindowExW(0, WC_TABCONTROLW, _T(""),
                            WS_CHILD | WS_VISIBLE | WS_CLIPSIBLINGS | TCS_FOCUSNEVER,
                            PX(12), PX(100), PX(576), PX(236), hwnd, (HMENU)11, hInst, NULL);
    SendMessage(g_tab, WM_SETFONT, (WPARAM)font, TRUE);
    /* 页签内边距：系统默认左右各 6px，中文标签挨得太紧。
       只加水平方向（16/2）——垂直方向加多了会把文字顶到页签上沿，
       因为页签高度是由字体决定的，不是由 padding 撑出来的。 */
    SendMessage(g_tab, TCM_SETPADDING, 0, MAKELPARAM(PX(16), PX(2)));
    /* 7.9：选项卡用系统原生绘制 */
    {
        TCITEMW ti;
        ZeroMemory(&ti, sizeof(ti));
        ti.mask = TCIF_TEXT;
        ti.pszText = (LPWSTR)L"时序列表";
        TabCtrl_InsertItem(g_tab, 0, &ti);
        ti.pszText = (LPWSTR)L"EDID 检查";
        TabCtrl_InsertItem(g_tab, 1, &ti);
        ti.pszText = (LPWSTR)L"使用说明";
        TabCtrl_InsertItem(g_tab, 2, &ti);
    }

    /* ---- 选项卡 1：时序列表 ---- */
    g_list = CreateWindow(WC_LISTVIEW, _T(""),
                          WS_CHILD | WS_VISIBLE | LVS_REPORT | LVS_SINGLESEL
                          | LVS_SHOWSELALWAYS,
                          PX(16), PX(124), PX(568), PX(186), hwnd, (HMENU)1, hInst, NULL);
    SendMessage(g_list, WM_SETFONT, (WPARAM)font, TRUE);
    /* 7.9：列表用系统原生绘制（含勾选框） */
    ListView_SetExtendedListViewStyle(g_list,
        LVS_EX_FULLROWSELECT | LVS_EX_CHECKBOXES | LVS_EX_DOUBLEBUFFER);
    {
        LVCOLUMN c; ZeroMemory(&c, sizeof(c));
        c.mask = LVCF_TEXT | LVCF_WIDTH | LVCF_SUBITEM;
        /* 四列布局（合计 547 = 568 − 2 − 19 滚动条）：
             时序 200 / EDID来源 66 / 切换 48 / 备注 233
           「切换」列只放纯数字（最长 “156”），48px 足够；多出来的 8px 给「备注」，
           让 “RGB 8bit” 这类内容更宽松，不会贴边。 */
        c.pszText = (LPTSTR)_T("时序（分辨率×刷新率）"); c.cx = PX(200);
        ListView_InsertColumn(g_list, 0, &c);
        c.pszText = (LPTSTR)_T("EDID来源"); c.cx = PX(66);
        ListView_InsertColumn(g_list, 1, &c);
        /* 这一列只显示切换次数（纯数字），没切过写 “—”。
           覆盖进度在底部状态行的「覆盖 x/y」里，不在这里重复。 */
        c.pszText = (LPTSTR)_T("切换"); c.cx = PX(48);
        ListView_InsertColumn(g_list, 2, &c);
        /* 备注 = 链路编码/位深/HDR ＋ 实际生效（不一致时）＋ 失败原因，一行看完 */
        c.pszText = (LPTSTR)_T("备注"); c.cx = PX(233);
        ListView_InsertColumn(g_list, 3, &c);
    }

    /* ---- 界面缩放 + 循环冻结（替代原来的“仅显示 EDID 模式 / 覆盖率”那一行） ---- */
    g_lblScale = CreateWindow(_T("STATIC"), _T("界面缩放:"), WS_CHILD | WS_VISIBLE | SS_CENTERIMAGE,
                              PX(16), PX(314), PX(64), PX(18), hwnd, NULL, hInst, NULL);
    SendMessage(g_lblScale, WM_SETFONT, (WPARAM)font, TRUE);

    g_cmbScale = CreateWindow(_T("COMBOBOX"), NULL,
                              WS_CHILD | WS_VISIBLE | WS_VSCROLL | CBS_DROPDOWNLIST
                              | CBS_HASSTRINGS | WS_TABSTOP,
                              PX(84), PX(309), PX(112), PX(240), hwnd, (HMENU)40, hInst, NULL);
    SendMessage(g_cmbScale, WM_SETFONT, (WPARAM)font, TRUE);
    SendMessageW(g_cmbScale, CB_ADDSTRING, 0, (LPARAM)L"跟随系统");
    SendMessageW(g_cmbScale, CB_ADDSTRING, 0, (LPARAM)L"100%");
    SendMessageW(g_cmbScale, CB_ADDSTRING, 0, (LPARAM)L"125%");
    SendMessageW(g_cmbScale, CB_ADDSTRING, 0, (LPARAM)L"150%");
    SendMessageW(g_cmbScale, CB_ADDSTRING, 0, (LPARAM)L"175%");
    SendMessageW(g_cmbScale, CB_ADDSTRING, 0, (LPARAM)L"200%");
    SendMessageW(g_cmbScale, CB_ADDSTRING, 0, (LPARAM)L"250%");
    SendMessage(g_cmbScale, CB_SETCURSEL, (WPARAM)scale_sel_of(g_scalePct), 0);

    g_chkMulti = CreateWindow(_T("BUTTON"), _T("全屏同切"),
                              WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX | WS_TABSTOP,
                              PX(430), PX(314), PX(158), PX(18), hwnd, (HMENU)42, hInst, NULL);
    SendMessage(g_chkMulti, WM_SETFONT, (WPARAM)font, TRUE);
    if (g_multiAll) SendMessage(g_chkMulti, BM_SETCHECK, BST_CHECKED, 0);

    g_chkEdid = CreateWindow(_T("BUTTON"), _T("仅 EDID"),
                             WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX | WS_TABSTOP,
                             PX(228), PX(314), PX(68), PX(18), hwnd, (HMENU)5, hInst, NULL);
    SendMessage(g_chkEdid, WM_SETFONT, (WPARAM)font, TRUE);
    sync_edid_checkbox();

    g_chkFreezeCnt = CreateWindow(_T("BUTTON"), _T("冻结计数"),
                                  WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX | WS_TABSTOP,
                                  PX(300), PX(314), PX(64), PX(18), hwnd, (HMENU)43, hInst, NULL);
    SendMessage(g_chkFreezeCnt, WM_SETFONT, (WPARAM)font, TRUE);
    if (g_freezeCounters) SendMessage(g_chkFreezeCnt, BM_SETCHECK, BST_CHECKED, 0);


    /* ---- 选项卡 2：EDID 检查 ---- */
    g_repEdit = CreateWindow(_T("EDIT"), _T(""),
                             WS_CHILD | WS_VISIBLE | WS_BORDER | WS_VSCROLL | WS_HSCROLL
                             | ES_MULTILINE | ES_READONLY | ES_AUTOVSCROLL | ES_AUTOHSCROLL,
                             PX(16), PX(124), PX(568), PX(178), hwnd, (HMENU)18, hInst, NULL);
    SendMessage(g_repEdit, WM_SETFONT, (WPARAM)mono, TRUE);
    SendMessage(g_repEdit, EM_SETLIMITTEXT, 200000, 0);

    g_btnRecheck = CreateWindow(_T("BUTTON"), _T("重新校验"),
                                WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                                PX(16), PX(306), PX(90), PX(24), hwnd, (HMENU)16, hInst, NULL);
    SendMessage(g_btnRecheck, WM_SETFONT, (WPARAM)font, TRUE);
    g_btnBase = CreateWindow(_T("BUTTON"), _T("存为基线"),
                             WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                             PX(110), PX(306), PX(90), PX(24), hwnd, (HMENU)30, hInst, NULL);
    SendMessage(g_btnBase, WM_SETFONT, (WPARAM)font, TRUE);
    g_btnDiff = CreateWindow(_T("BUTTON"), _T("对比基线"),
                             WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                             PX(204), PX(306), PX(90), PX(24), hwnd, (HMENU)31, hInst, NULL);
    SendMessage(g_btnDiff, WM_SETFONT, (WPARAM)font, TRUE);
    g_btnExpRep = CreateWindow(_T("BUTTON"), _T("导出报告"),
                               WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                               PX(298), PX(306), PX(90), PX(24), hwnd, (HMENU)17, hInst, NULL);
    SendMessage(g_btnExpRep, WM_SETFONT, (WPARAM)font, TRUE);
    g_btnExpHtml = CreateWindow(_T("BUTTON"), _T("导出HTML"),
                                WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                                PX(392), PX(306), PX(90), PX(24), hwnd, (HMENU)32, hInst, NULL);
    SendMessage(g_btnExpHtml, WM_SETFONT, (WPARAM)font, TRUE);
    g_btnHdr = CreateWindow(_T("BUTTON"), _T("HDR 开/关"),
                            WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                            PX(492), PX(0), PX(76), PX(24), hwnd, (HMENU)45, hInst, NULL);
    SendMessage(g_btnHdr, WM_SETFONT, (WPARAM)font, TRUE);

    g_btnExpEdid = CreateWindow(_T("BUTTON"), _T("导出EDID"),
                                WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                                PX(486), PX(306), PX(90), PX(24), hwnd, (HMENU)9, hInst, NULL);
    SendMessage(g_btnExpEdid, WM_SETFONT, (WPARAM)font, TRUE);

    /* 切换日志：每一轮切到哪、实际生效成什么、为什么失败，导出 CSV 直接贴报告 */
    g_btnExpLog = CreateWindow(_T("BUTTON"), _T("切换日志"),
                               WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON | WS_TABSTOP,
                               PX(486), PX(306), PX(90), PX(24), hwnd, (HMENU)47, hInst, NULL);
    SendMessage(g_btnExpLog, WM_SETFONT, (WPARAM)font, TRUE);

    /* ---- 选项卡 3：使用说明 ---- */
    build_help_pretty();
    g_helpEdit = CreateWindow(_T("EDIT"), g_helpPretty,
                              WS_CHILD | WS_VISIBLE | WS_BORDER | WS_VSCROLL
                              | ES_MULTILINE | ES_READONLY | ES_AUTOVSCROLL,
                              PX(16), PX(124), PX(568), PX(208), hwnd, (HMENU)19, hInst, NULL);
    SendMessage(g_helpEdit, WM_SETFONT, (WPARAM)font, TRUE);
    SendMessage(g_helpEdit, EM_SETLIMITTEXT, 200000, 0);
    SendMessage(g_helpEdit, EM_SETMARGINS, EC_LEFTMARGIN | EC_RIGHTMARGIN,
                MAKELONG(PX(10), PX(10)));

    /* ---- bottom 3 status lines ----
       No STATIC children: painted by the main window WM_PAINT (paint_status_lines),
       so a text update is ONE atomic repaint - no erase/draw flicker. */

    /* 控件创建完：强制整表重排一次（同时按当前布局 DPI 校准列宽） */
    g_lastCliW = -1; g_lastCliH = -1; g_lastDpi = 0;
    layout_all(hwnd);
    show_tab(0);
    fill_monitor_combo();
}

/* 分辨率/缩放变化后保持窗口固定大小：绝不缩放，只在必要时挪位置。
   同时记住用户看到的“家位置”——切到小分辨率被挤到角上以后，大分辨率回来要能
   自动放回原处；否则长期运行会越挤越偏，最后拖都拖不回来。 */
static void clamp_window(HWND hwnd)
{
    RECT wr, wa; int w, h, x, y;
    if (!GetWindowRect(hwnd, &wr)) return;
    if (!SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) return;
    w = wr.right - wr.left; h = wr.bottom - wr.top;
    if (w <= 0 || h <= 0) return;

    /* 窗口完整落在工作区内 => 这就是用户认可的位置，记下来 */
    if (wr.left >= wa.left && wr.top >= wa.top &&
        wr.left + w <= wa.right && wr.top + h <= wa.bottom) {
        g_homeX = wr.left; g_homeY = wr.top; g_haveHome = TRUE;
    }

    x = wr.left; y = wr.top;
    if (g_haveHome && g_homeX >= wa.left && g_homeY >= wa.top &&
        g_homeX + w <= wa.right && g_homeY + h <= wa.bottom) {
        x = g_homeX; y = g_homeY;                       /* 工作区够大：回家 */
    } else {
        if (x + w > wa.right)  x = wa.right - w;
        if (y + h > wa.bottom) y = wa.bottom - h;
        if (x < wa.left) x = wa.left;
        if (y < wa.top)  y = wa.top;
    }
    if (x != wr.left || y != wr.top)
        SetWindowPos(hwnd, NULL, x, y, 0, 0,
                     SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_NOREDRAW);
}

/* 把窗口钉回“固定尺寸”（客户区 CLI_W×CLI_H），防止任何外力拉伸。
   判据用“客户区”而不是整窗：整窗含边框，取舍入误差时容易反复触发。 */
static void enforce_window_size(HWND hwnd)
{
    int w, h; RECT cr, wr;
    /* 可缩放模式：用户选的尺寸就是尺寸，只在小于下限时兜底 */
    if (is_resizable_window()) {
        if (GetClientRect(hwnd, &cr) &&
            (cr.right - cr.left) >= PX(480) && (cr.bottom - cr.top) >= PX(320)) {
            layout_all(hwnd);
            return;
        }
    }
    window_size_for_layout(hwnd, &w, &h);
    if (!GetClientRect(hwnd, &cr)) return;
    if ((cr.right - cr.left) != PX(CLI_W) || (cr.bottom - cr.top) != PX(CLI_H)) {
        if (!GetWindowRect(hwnd, &wr)) return;
        /* 不在这里重画：交回 layout_all 一次性整窗刷新 */
        SetWindowPos(hwnd, NULL, wr.left, wr.top, w, h,
                     SWP_NOZORDER | SWP_NOACTIVATE | SWP_NOREDRAW);
    }
    /* 尺寸真的变了就立刻重排，不等下一次消息（否则控件会停在旧坐标） */
    layout_all(hwnd);
}

/* 按新 DPI 重建整个界面（默认布局 DPI 恒为 100%，此函数为通用性保留） */
static void rebuild_ui(HWND hwnd)
{
    HFONT old;
    int tabSel = g_tab ? (int)SendMessage(g_tab, TCM_GETCURSEL, 0, 0) : 0;
    BOOL wantEdid = g_edidFilter;
    snapshot_selection();
    destroy_children(hwnd);
    old = g_uiFont; g_uiFont = make_ui_font(g_dpi); if (old) DeleteObject(old);
    old = g_uiFontBold; g_uiFontBold = make_ui_font_bold(g_dpi); if (old) DeleteObject(old);
    old = g_monoFont; g_monoFont = make_mono_font(g_dpi); if (old) DeleteObject(old);
    create_ui(hwnd);
    apply_filter();
    fill_list();
    restore_selection(g_edidOk && wantEdid);
    edid_check();
    show_report();
    if (tabSel > 0) show_tab(tabSel);
    update_status();
    update_select_all_button();
    /* 关键：重建后必须还原循环按钮状态，否则“停止并恢复”会被置灰 */
    loop_set_ui_enabled(g_looping);
    sync_scale_combo();
    sync_max_button();
}

/* 切换界面缩放：重算布局 DPI 并整表重建，窗口尺寸也跟着变 */
static void apply_scale_pct(int pct)
{
    if (pct == g_scalePct) return;
    g_scalePct = pct;
    if (!g_mainWnd) return;
    g_sysDpi = get_window_dpi(g_mainWnd);
    g_dpi = compute_layout_dpi(g_sysDpi);
    g_lastCliW = -1; g_lastCliH = -1; g_lastDpi = 0;
    /* 顺序很重要：必须“先把窗口调成新比例该有的大小”，再重建界面。
       反过来的话，重建时窗口还是旧的小尺寸，布局自愈会把比例又拉回去，
       表现就是“设任何百分比都还是 100%”。 */
    {
        int w = 0, h = 0;
        window_size_for_layout(g_mainWnd, &w, &h);
        if (w > 0 && h > 0)
            SetWindowPos(g_mainWnd, NULL, 0, 0, w, h,
                         SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
    }
    rebuild_ui(g_mainWnd);
    clamp_window(g_mainWnd);
    if (g_cmbScale) SendMessage(g_cmbScale, CB_SETCURSEL, (WPARAM)scale_sel_of(g_scalePct), 0);
    g_scW = -1;                        /* 让自检下一拍无论如何整窗重绘一次 */
    force_repaint_all(g_mainWnd);
    settings_save();
}

/* “仅选高刷”：勾选刷新率 ≥120Hz 的模式；若都没有则勾选最高那一档 */
static void select_high_refresh(void)
{
    DWORD maxf = 0, thr; int i, n = ListView_GetItemCount(g_list), cnt = 0;
    for (i = 0; i < g_nmodes; i++)
        if (g_modes[i].freq > maxf) maxf = g_modes[i].freq;
    if (maxf == 0) return;
    thr = (maxf >= 120) ? 120 : maxf;
    for (i = 0; i < n; i++) {
        int on = (i < g_nmodes && g_modes[i].freq >= thr);
        if (on) cnt++;
        ListView_SetItemState(g_list, i,
            INDEXTOSTATEIMAGEMASK(on ? 2 : 1), LVIS_STATEIMAGEMASK);
    }
    snapshot_selection();
    update_select_all_button();
    update_status();
    {
        TCHAR m[200];
        XSNPRINTF(m, sizeof(m) / sizeof(TCHAR),
                  _T("已勾选刷新率 ≥ %luHz 的 %d 组时序（最高 %luHz），可直接点“开始循环(&L)”。"),
                  (unsigned long)thr, cnt, (unsigned long)maxf);
        set_status_line(0, m);
    }
}

/* 窗口是否放得进当前工作区（放不进就要把布局比例降下来，否则底部行/状态行会被挤出屏幕） */
static BOOL window_fits_workarea(HWND hwnd)
{
    RECT wa, wr;
    if (!hwnd) return TRUE;
    if (!SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) return TRUE;
    if (!GetWindowRect(hwnd, &wr)) return TRUE;
    if ((wr.right - wr.left) > (wa.right - wa.left) + 2) return FALSE;
    if ((wr.bottom - wr.top) > (wa.bottom - wa.top) + 2) return FALSE;
    return TRUE;
}

/* 用户点过“最大化”：让窗口始终撑到“刚好放下全部时序”。
   这样无论选哪个缩放比、切到哪个分辨率，窗口都会自动跟着变大变小。 */
static void apply_pseudo_max(HWND hwnd)
{
    int mw = 0, mh = 0;
    RECT wr;
    if (!hwnd || !g_pseudoMax) return;
    content_max_window_size(hwnd, &mw, &mh);
    if (mw <= 0 || mh <= 0) return;
    /* 不能撑得比屏幕还大：低分辨率下底部的三条状态行会被挤到屏幕外。
       按当前工作区夹一下 —— 屏幕小就少显示几行（出现滚动条），
       分辨率切高、屏幕变大时窗口自然又跟着变大。 */
    {
        RECT wa;
        if (SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) {
            int aw = wa.right - wa.left, ah = wa.bottom - wa.top;
            if (aw > 0 && mw > aw) mw = aw;
            if (ah > 0 && mh > ah) mh = ah;
        }
    }
    if (GetWindowRect(hwnd, &wr) &&
        (wr.right - wr.left) == mw && (wr.bottom - wr.top) == mh) return;
    SetWindowPos(hwnd, NULL, 0, 0, mw, mh, SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
    layout_all(hwnd);
}

/* 让界面缩放真正生效的唯一入口：
   把窗口调成该 DPI 下的设计尺寸 → 重建界面 → 重排。
   以前各条路径（DPI 变化 / 切分辨率 / 停止循环）只改 g_dpi 不调窗口，
   结果“比例改了但窗口没变”，布局自愈又把比例拉回去 —— 表现就是“显示 150% 实际 100%”。 */
static void apply_layout_dpi(HWND hwnd, UINT dpi)
{
    int w = 0, h = 0;
    RECT wa;
    if (!hwnd) return;
    if (dpi < 60) dpi = 60;
    if (dpi > 400) dpi = 400;
    /* 桌面装不下就按工作区往下调，保证整界面始终可见 */
    if (SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) {
        int aw = wa.right - wa.left, ah = wa.bottom - wa.top;
        while (dpi > 60) {
            int cw = (int)((long)dpi * CLI_W / 96);
            int chh = (int)((long)dpi * CLI_H / 96);
            if (cw + 16 <= aw && chh + 48 <= ah) break;
            dpi -= 4;
        }
    }
    g_dpi = dpi;
    g_lastCliW = -1; g_lastCliH = -1; g_lastDpi = 0;
    window_size_for_layout(hwnd, &w, &h);
    if (w > 0 && h > 0)
        SetWindowPos(hwnd, NULL, 0, 0, w, h,
                     SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
    rebuild_ui(hwnd);
    clamp_window(hwnd);
    layout_all(hwnd);
    sync_scale_combo();
    apply_pseudo_max(hwnd);        /* 最大化状态：按新比例重新撑满 */
}

/* 窗口比“当前缩放应有的尺寸”还小（循环里被小分辨率挤小了）：让它长回来。 */
static void ensure_window_matches_scale(HWND hwnd)
{
    UINT want;
    RECT cr;
    int needW, needH;
    if (!hwnd || g_looping) return;
    if (!GetClientRect(hwnd, &cr)) return;
    want = compute_layout_dpi(get_window_dpi(hwnd));
    needW = (int)((long)want * CLI_W / 96);
    needH = (int)((long)want * CLI_H / 96);
    if ((cr.right - cr.left) >= needW && (cr.bottom - cr.top) >= needH) {
        if (want != g_dpi && want > g_dpi) apply_layout_dpi(hwnd, want);
        return;
    }
    apply_layout_dpi(hwnd, want);
}

/* 撑满/还原 按钮的文字跟着状态走 */
static void sync_max_button(void)
{
    if (g_btnMax) SetWindowText(g_btnMax, g_pseudoMax ? _T("还原(&M)") : _T("撑满(&M)"));
}

/* 把“界面缩放”下拉的显示和 g_scalePct 对齐（重建界面后也要对上） */
static void sync_scale_combo(void)
{
    if (!g_cmbScale) return;
    SendMessage(g_cmbScale, CB_SETCURSEL, (WPARAM)scale_sel_of(g_scalePct), 0);
}

/* 暂停/继续：暂停时停掉推进定时器、用时定格；继续时恢复 */
static void sync_pause_button(void)
{
    if (!g_btnPause) return;
    SetWindowText(g_btnPause, g_paused ? _T("继续(&P)") : _T("暂停(&P)"));
    EnableWindow(g_btnPause, (g_looping && g_loopCount > 0) ? TRUE : FALSE);
}

static void toggle_pause(HWND hwnd)
{
    if (!g_looping) return;
    if (!g_paused) {
        g_paused = TRUE;
        g_pauseStart = GetTickCount();
        KillTimer(hwnd, 1);          /* 停止推进模式 */
        KillTimer(hwnd, 2);          /* 停止每秒刷新（用时已定格） */
        update_status();
        set_status_line(0, _T("循环已暂停：当前模式下保持不动，按“继续(&P)”或 P 键恢复。"));
    } else {
        DWORD sec;
        g_pauseAccum += GetTickCount() - g_pauseStart;
        g_paused = FALSE;
        sec = g_timerSec ? (DWORD)g_timerSec * 1000u : 7000u;
        SetTimer(hwnd, 1, sec, NULL);
        SetTimer(hwnd, 2, 1000, NULL);
        update_status();
    }
    sync_pause_button();
}

/* 换了一台显示器：把上一台留下的勾选、统计、覆盖率、回退点全部清掉，
   否则新显示器的同分辨率模式会被继承勾选，看起来像是“有残留勾选”。 */
static void clear_monitor_state(void)
{
    g_selN = 0;
    g_haveSel = FALSE;
    hits_reset();
    apply_log_reset();
    g_covN = 0;
    g_statCycles = 0; g_statSwitches = 0; g_statFail = 0;
    g_statElapsed = 0; g_statStartTick = GetTickCount();
    g_manPrevValid = FALSE;
    if (g_btnBreak) EnableWindow(g_btnBreak, FALSE);
}

/* 手动双击切换后回退到切换前的模式（ESC 与“停止并恢复”按钮共用） */
static void restore_manual_mode(HWND hwnd)
{
    DEVMODEA dm;
    LONG r;
    if (!g_manPrevValid) return;
    ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
    dm.dmFields = DM_BITSPERPEL | DM_PELSWIDTH | DM_PELSHEIGHT | DM_DISPLAYFREQUENCY;
    dm.dmBitsPerPel = g_manPrevBpp ? g_manPrevBpp : 32;
    dm.dmPelsWidth = g_manPrevW;
    dm.dmPelsHeight = g_manPrevH;
    dm.dmDisplayFrequency = g_manPrevF;
    r = ChangeDisplaySettingsExA(sel_dev(), &dm, NULL, CDS_UPDATEREGISTRY, NULL);
    g_manPrevValid = FALSE;
    if (r == DISP_CHANGE_SUCCESSFUL) {
        if (g_patMode != PAT_OFF) { g_patStage = -1; pattern_advance(hwnd); }
        refresh_list_text(); update_status();
        set_status_line(0, _T("已切回手动切换前的分辨率/刷新率。"));
    } else {
        set_status_line(0, _T("切回原模式失败：该模式可能已不可用，请手动重新读取 EDID。"));
    }
}

static void reset_stats(void)
{
    BOOL wasFrozen = g_freezeCounters;
    hits_reset();                      /* 全部清零（按 分辨率×刷新率×格式 全局表，不分是否勾选） */
    apply_log_reset();
    g_covN = 0;
    g_statCycles = 0; g_statSwitches = 0; g_statFail = 0; g_statElapsed = 0;
    g_statStartTick = GetTickCount();
    g_rowSigValid = FALSE;             /* 行指纹作废：保证每一行都重画 */
    g_freezeCounters = FALSE;          /* 手动重置必须立刻看得见，不受冻结影响 */
    refresh_list_text();
    update_status();
    repaint_bottom_row();
    g_freezeCounters = wasFrozen;
}

/* 主题刷子：启动建一次。COLOR_BTNFACE 是 240 灰，和浅色卡片底对不上，
   所以窗口底、标签底都换成自己的一份 UI_BG。 */
static void theme_init(void)
{
    if (!g_bgBrush)   g_bgBrush   = CreateSolidBrush(UI_BG);
    if (!g_editBrush) g_editBrush = CreateSolidBrush(RGB(255, 255, 255));
}

static void theme_done(void)
{
    if (g_bgBrush)   { DeleteObject(g_bgBrush);   g_bgBrush = NULL; }
    if (g_editBrush) { DeleteObject(g_editBrush); g_editBrush = NULL; }
}

static LRESULT CALLBACK WndProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp)
{
    switch (msg) {
    case WM_CREATE:
        g_mainWnd = hwnd;
        SetLayeredWindowAttributes(hwnd, 0, 0, LWA_ALPHA);   /* 构建期间完全透明 */
        /* 先用“窗口真实 DPI”定布局：GetDpiForSystem() 在 PerMonitorV2 进程里给的是
           系统 DPI，和窗口所在显示器可能差一档，会导致边框与控件按两个比例排 */
        g_sysDpi = get_window_dpi(hwnd);
        g_dpi = compute_layout_dpi(g_sysDpi);
        /* 7.9：不做 DWM 圆角 */
        fmt_refresh_from_dc();      /* 启动先取一次链路色彩格式 */
        /* 启动时也要按“当前屏幕”夹一下比例：
           小屏 + 大缩放（例如 720x576 屏配 150%）下，设计尺寸会比屏幕还大，
           底部那行和三条状态行就会被挤到屏幕外。 */
        {
            RECT wa0;
            if (SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa0, 0)) {
                int aw0 = wa0.right - wa0.left, ah0 = wa0.bottom - wa0.top;
                while (g_dpi > 60) {
                    int cw0 = (int)((long)g_dpi * CLI_W / 96);
                    int ch0 = (int)((long)g_dpi * CLI_H / 96);
                    if (aw0 <= 0 || ah0 <= 0) break;
                    if (cw0 + 40 <= aw0 && ch0 + 90 <= ah0) break;
                    g_dpi -= 4;
                }
            }
        }
        /* 关键：窗口是创建前按“估算比例”算的大小，这里拿到真实 DPI 后必须
           把窗口调到“当前比例对应的设计尺寸”，否则客户区会比设计尺寸小，
           布局自愈就会把比例又拉回去 —— 表现就是“设任何缩放都像 100%”。 */
        {
            int w0 = 0, h0 = 0;
            window_size_for_layout(hwnd, &w0, &h0);
            if (w0 > 0 && h0 > 0)
                SetWindowPos(hwnd, NULL, 0, 0, w0, h0,
                             SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
        }
        enumerate_target_monitors();
        /* 恢复上次选中的显示器（多屏场景省得每次重选） */
        if (g_lastMonId[0]) {
            int mi;
            for (mi = 0; mi < g_tmonN; mi++) {
                if ((g_tmon[mi].instId[0] && inst_match(g_tmon[mi].instId, g_lastMonId)) ||
                    (g_tmon[mi].monId[0] && inst_match(g_tmon[mi].monId, g_lastMonId))) {
                    g_tmonSel = mi;
                    break;
                }
            }
        }
        create_ui(hwnd);
        enum_modes();
        g_edidOk = read_monitor_edid();
        /* 不再因为“这台显示器 EDID 读不到”就把用户的勾选关掉：
           勾选状态是用户偏好，应当保留；没 EDID 时 apply_filter 自己会退化成列全部。 */
        sync_edid_checkbox();
        if (!g_edidOk) g_pendingWarn = TRUE;
        apply_filter(); fill_list();
        edid_check(); show_report();
        update_status(); update_select_all_button();
        clamp_window(hwnd);
        enforce_window_size(hwnd);
        SetTimer(hwnd, 7, 2000, NULL);   /* 设置自动落盘 */
        SetTimer(hwnd, 8, 1000, NULL);   /* 列表自检（可见但没画出来时自愈） */
        /* 空闲跟随：1.5 秒看一眼链路的颜色格式/位深/HDR。
           为什么必须单独一个定时器：原来的 1Hz 状态刷新（id=2）只在“开始循环”时才挂，
           停止状态下根本没有周期性刷新。于是用户在显卡驱动面板把 RGB 改成 YCbCr444，
           工具要等到下一次“重读 EDID / 切模式”才会更新备注列 —— 看起来就是“识别不准”。
           这里只做读 + 变化行局部重绘（行指纹兜底），不会闪。 */
        SetTimer(hwnd, 12, 1500, NULL);
        return 0;

    case WM_ERASEBKGND:
        /* 背景统一放到 WM_PAINT 里刷。否则每次重绘都是“整窗擦成底色 → 子控件再画”，
           切分辨率时就能看到字体先消失一帧的闪烁 */
        return 1;

    /* 静态标签：透明底 + 正文色。
       不接管这一条的话，换成浅色底以后每个标签周围都会留一块系统灰（240,240,240）
       的方块，看起来像控件没对齐。 */
    case WM_CTLCOLORSTATIC: {
        HDC dc = (HDC)wp;
        SetBkMode(dc, TRANSPARENT);
        SetTextColor(dc, UI_TEXT);
        return (LRESULT)(g_bgBrush ? g_bgBrush : (HBRUSH)(COLOR_BTNFACE + 1));
    }
    /* 只读报告框 / 使用说明框 / 间隔输入框：纯白底，和卡片底色区分开 */
    case WM_CTLCOLOREDIT:
    case WM_CTLCOLORLISTBOX: {
        HDC dc = (HDC)wp;
        SetTextColor(dc, UI_TEXT);
        SetBkColor(dc, RGB(255, 255, 255));
        return (LRESULT)(g_editBrush ? g_editBrush : (HBRUSH)(COLOR_WINDOW + 1));
    }

    case WM_PAINT: {
        /* 双缓冲：整条状态行先画到内存位图，最后一次性 BitBlt 上屏。
           直接 FillRect+DrawText 是两次可见动作，状态行每秒都在走秒，
           肉眼就能看到“先空一下、再出字”的闪。改成单次位块传送后不存在中间态。 */
        PAINTSTRUCT ps;
        HDC dc = BeginPaint(hwnd, &ps);
        {
            RECT ur = ps.rcPaint;      /* 注意：BeginPaint 之后 GetUpdateRect 已经是空的 */
            if (!IsRectEmpty(&ur)) {
                int uw = ur.right - ur.left, uh = ur.bottom - ur.top;
                HDC mem = CreateCompatibleDC(dc);
                HBITMAP bm = mem ? CreateCompatibleBitmap(dc, uw, uh) : NULL;
                if (mem && bm) {
                    HGDIOBJ oldBm = SelectObject(mem, bm);
                    SetViewportOrgEx(mem, -ur.left, -ur.top, NULL);
                    FillRect(mem, &ur, g_bgBrush ? g_bgBrush : (HBRUSH)(COLOR_BTNFACE + 1));
                    paint_status_lines(mem);          /* bottom 3 status lines drawn here */
                    SetViewportOrgEx(mem, 0, 0, NULL);
                    BitBlt(dc, ur.left, ur.top, uw, uh, mem, 0, 0, SRCCOPY);
                    SelectObject(mem, oldBm);
                    DeleteObject(bm);
                    DeleteDC(mem);
                } else {
                    if (bm) DeleteObject(bm);
                    if (mem) DeleteDC(mem);
                    {
                    HBRUSH bg2 = CreateSolidBrush(UI_BG);
                    FillRect(dc, &ps.rcPaint, bg2);
                    DeleteObject(bg2);
                }
                    paint_status_lines(dc);
                }
            }
        }
        EndPaint(hwnd, &ps);
        return 0; }



    case WM_SIZING: {
        /* 拖动改变大小时：上限仍是“刚好放下全部时序”，到顶就拉不动。
           最大化不走这里（系统最大化 = 铺满工作区）。 */
        RECT *r = (RECT *)lp;
        int mw = 0, mh = 0, minw = 0, minh = 0;
        content_max_window_size(hwnd, &mw, &mh);
        window_size_for_layout(hwnd, &minw, &minh);
        if (mw > 0 && r->right - r->left > mw) {
            if (wp == WMSZ_LEFT || wp == WMSZ_TOPLEFT || wp == WMSZ_BOTTOMLEFT)
                r->left = r->right - mw;
            else
                r->right = r->left + mw;
        }
        if (mh > 0 && r->bottom - r->top > mh) {
            if (wp == WMSZ_TOP || wp == WMSZ_TOPLEFT || wp == WMSZ_TOPRIGHT)
                r->top = r->bottom - mh;
            else
                r->bottom = r->top + mh;
        }
        if (minw > 0 && r->right - r->left < minw) {
            if (wp == WMSZ_LEFT || wp == WMSZ_TOPLEFT || wp == WMSZ_BOTTOMLEFT)
                r->left = r->right - minw;
            else
                r->right = r->left + minw;
        }
        if (minh > 0 && r->bottom - r->top < minh) {
            if (wp == WMSZ_TOP || wp == WMSZ_TOPLEFT || wp == WMSZ_TOPRIGHT)
                r->top = r->bottom - minh;
            else
                r->bottom = r->top + minh;
        }
        return TRUE;
    }


    case WM_SYSCOMMAND: {
        /* 最大化 = 撑到“刚好放下全部时序”（比标准最大化好看）；
           系统真最大化（拖到顶端/Win+Up）也统一转成它，避免 -8 偏移错位。 */
        UINT sc = (UINT)(wp & 0xFFF0);
        if (sc == SC_MAXIMIZE) {
            if (!g_pseudoMax) {
                GetWindowRect(hwnd, &g_preMaxRect);
                g_pseudoMax = TRUE;
                apply_pseudo_max(hwnd);
            } else {
                g_pseudoMax = FALSE;
                SetWindowPos(hwnd, NULL, g_preMaxRect.left, g_preMaxRect.top,
                             g_preMaxRect.right - g_preMaxRect.left,
                             g_preMaxRect.bottom - g_preMaxRect.top,
                             SWP_NOZORDER | SWP_NOACTIVATE);
                clamp_window(hwnd);
                layout_all(hwnd);
            }
            return 0;
        }
        if (sc == SC_RESTORE && g_pseudoMax) {
            g_pseudoMax = FALSE;
            SetWindowPos(hwnd, NULL, g_preMaxRect.left, g_preMaxRect.top,
                         g_preMaxRect.right - g_preMaxRect.left,
                         g_preMaxRect.bottom - g_preMaxRect.top,
                         SWP_NOZORDER | SWP_NOACTIVATE);
            clamp_window(hwnd);
            layout_all(hwnd);
            return 0;
        }
        break;
    }

    case WM_GETMINMAXINFO: {
        /* 只限制下限；上限交给系统 —— 这样“最大化”就是标准的铺满工作区，
           标题栏会出现正常的“还原”按钮，也不再有 -8 偏移错位。
           “拖到刚好放下全部时序就拉不动”由 WM_SIZING 负责。 */
        MINMAXINFO *mm = (MINMAXINFO *)lp;
        int w = 0, h = 0;
        int mw = 0, mh = 0;
        window_size_for_layout(hwnd, &w, &h);
        content_max_window_size(hwnd, &mw, &mh);
        if (w > 0) mm->ptMinTrackSize.x = w;
        if (h > 0) mm->ptMinTrackSize.y = h;
        /* 上限 = 刚好放下全部时序：往下/往右拉到这里就停（最大化已被我们拦截，不会有 -8 偏移） */
        if (mw > 0 && mw >= w) mm->ptMaxTrackSize.x = mw;
        if (mh > 0 && mh >= h) mm->ptMaxTrackSize.y = mh;
        return 0; }


    case WM_SIZE:
        if (wp == SIZE_MAXIMIZED && !g_pseudoMax) {
            WINDOWPLACEMENT wp2;
            ZeroMemory(&wp2, sizeof(wp2)); wp2.length = sizeof(wp2);
            if (GetWindowPlacement(hwnd, &wp2)) {
                g_preMaxRect = wp2.rcNormalPosition;
                g_pseudoMax = TRUE;
                ShowWindow(hwnd, SW_RESTORE);
                apply_pseudo_max(hwnd);
                layout_all(hwnd);
                return 0;
            }
        }
        if (wp != SIZE_MINIMIZED) {
            /* 拖动过程中：不重排、不重绘子控件。
               每挪一像素就重排一次会把列表整块重画（25 行），看起来就是闪；
               松手（WM_EXITSIZEMOVE）后统一排一次，中间只看到窗口边框在动。 */
            if (g_inSizeMove) {
                /* 拖动中不重排，但要把新露出/被裁掉的区域刷成底色，否则会有残影 */
                InvalidateRect(hwnd, NULL, FALSE);
                return 0;
            }
            layout_all(hwnd);
        }
        return 0;

    case WM_ENTERSIZEMOVE:
        g_pseudoMax = FALSE;   /* 手动改过尺寸就不再算最大化状态 */
        g_inSizeMove = TRUE;
        return 0;

    case WM_EXITSIZEMOVE: {
        g_inSizeMove = FALSE;
        g_lastCliW = -1; g_lastCliH = -1; g_lastDpi = 0;   /* 强制重排一次 */
        if (g_mainWnd) { layout_all(g_mainWnd); force_repaint_all(g_mainWnd); }
        if (is_resizable_window()) {
            RECT cr;
            if (GetClientRect(hwnd, &cr)) {
                UINT nd = dpi_for_client(cr.right - cr.left, cr.bottom - cr.top);
                if (nd != g_dpi) {
                    g_dpi = nd;
                    g_lastCliW = -1; g_lastCliH = -1; g_lastDpi = 0;
                    rebuild_ui(hwnd);
                } else {
                    layout_all(hwnd);
                }
            }
        }
        /* 用户手动挪完窗口：把它记成新的“家位置”，
           这样后面切小分辨率被挤走时，还能回到用户自己选的位置 */
        RECT wr, wa;
        int w, h;
        if (GetWindowRect(hwnd, &wr) && SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) {
            w = wr.right - wr.left; h = wr.bottom - wr.top;
            if (wr.left >= wa.left && wr.top >= wa.top &&
                wr.left + w <= wa.right && wr.top + h <= wa.bottom) {
                g_homeX = wr.left; g_homeY = wr.top; g_haveHome = TRUE;
            }
        }
        /* 手动拖到“刚好撑满全部时序”的尺寸：也记为最大化状态，
           否则跟随系统(无 DPI 变化)下拖到最大，切分辨率时不会继续撑满 */
        {
            int mw = 0, mh = 0;
            RECT wr2;
            content_max_window_size(hwnd, &mw, &mh);
            if (mw > 0 && mh > 0 && GetWindowRect(hwnd, &wr2) &&
                abs((int)((wr2.right - wr2.left) - mw)) <= 6 &&
                abs((int)((wr2.bottom - wr2.top) - mh)) <= 6) {
                g_pseudoMax = TRUE;
            }
        }
        return 0; }

    case WM_NOTIFY: {
        LPNMHDR nh = (LPNMHDR)lp;
        /* 列表：斑马纹 / 当前行高亮（只改颜色，不接管绘制） */
        if (nh->idFrom == 1 && nh->code == NM_CUSTOMDRAW) {
            return list_custom_draw((LPNMLVCUSTOMDRAW)lp);
        }
        if (nh->idFrom == 1 && nh->code == NM_DBLCLK) {
            int idx = ListView_GetNextItem(g_list, -1, LVNI_SELECTED);
            if (idx >= 0) {
                /* 先记下当前模式：切过去黑屏时按 ESC 能回来 */
                {
                    DEVMODEA cur;
                    ZeroMemory(&cur, sizeof(cur)); cur.dmSize = sizeof(cur);
                    if (EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &cur)) {
                        g_manPrevW = cur.dmPelsWidth;
                        g_manPrevH = cur.dmPelsHeight;
                        g_manPrevF = cur.dmDisplayFrequency;
                        g_manPrevBpp = cur.dmBitsPerPel;
                        g_manPrevValid = TRUE;
                    }
                }
                if (g_looping)
                    MessageBox(hwnd, _T("循环运行中，请先停止后再手动切换。"),
                               _T("自动切换显示器模式"), MB_OK | MB_ICONINFORMATION);
                else {
                    /* 注意：APPLY_OK 的值是 0，所以这里必须用 apply_ok() 判断，
                       不能写 if (apply_mode(...)) —— 那样“真正切换成功”会被当成失败
                       弹“无法切换”，只有 APPLY_SKIP(=1) 才走成功分支。 */
                    int res = apply_mode(idx, FALSE, TRUE);   /* 写注册表：断电重连后仍保持该时序 */
                    /* 手动切换也要记一笔：否则「切换」列不计次、备注列永远看不到
                       “✘位深未达标 / 实际生效不一致”这类信息，等于白点。 */
                    hit_add_result(idx, res);
                    apply_log_add(idx, res);
                    if (apply_ok(res)) {
                        /* 手动切换同样跟随测试画面，便于单独观察一组时序 */
                        if (g_patMode != PAT_OFF) { g_patStage = -1; pattern_advance(hwnd); }
                        refresh_list_text(); update_status();
                        set_status_line(0,
                        _T("已临时切换到该分辨率/刷新率（不写注册表）；按 ESC 或“停止并恢复”可切回。"));
                        if (g_btnBreak) EnableWindow(g_btnBreak, g_manPrevValid ? TRUE : FALSE);
                    } else {
                        refresh_list_text();
                        MessageBox(hwnd, _T("该模式当前无法切换（CDS 检测未通过）。"),
                                   _T("自动切换显示器模式"), MB_OK | MB_ICONWARNING);
                    }
                }
            }
        } else if (nh->idFrom == 11 && nh->code == TCN_SELCHANGE) {
            int sel = (int)SendMessage(g_tab, TCM_GETCURSEL, 0, 0);
            show_tab(sel);
            /* 切到“EDID 检查”时顺手按最新勾选情况重新校验一次 */
            if (sel == 1) { edid_check(); show_report(); }
        }
        return 0; }

       case WM_DEVICECHANGE:
           /* 显示器插拔 / EDID 变化：防抖 1.5 秒后自动重读，避免“换了显示器还看旧 EDID” */
        if (wp == DBT_DEVNODES_CHANGED || wp == DBT_DEVICEARRIVAL ||
            wp == DBT_DEVICEREMOVECOMPLETE) {
            SetTimer(hwnd, 5, 1500, NULL);
        }
        return TRUE;
    case WM_COMMAND:
        switch (LOWORD(wp)) {
        case 10:   /* 显示器下拉框 */
            if (HIWORD(wp) == CBN_SELCHANGE) {
                int s = (int)SendMessageW(g_combo, CB_GETCURSEL, 0, 0);
                if (s >= 0 && s != g_tmonSel && s < g_tmonN && !g_looping) {
                    g_tmonSel = s;
                    clear_monitor_state();     /* 新显示器：从“全不勾选”开始 */
                    g_settingsDirty = TRUE; settings_save();
                    enum_modes();
                    g_edidOk = read_monitor_edid();
                    /* 同上：保留用户勾选，不要自动取消 */
                    sync_edid_checkbox();
                    apply_filter(); fill_list();
                    edid_check(); show_report();
                    update_status(); update_select_all_button();
                }
            }
            return 0;

        case 40:  /* 界面缩放 */
            if (HIWORD(wp) == CBN_SELCHANGE) {
                int sel = (int)SendMessageW(g_cmbScale, CB_GETCURSEL, 0, 0);
                if (sel >= 0) { apply_scale_pct(scale_pct_of(sel)); g_settingsDirty = TRUE; settings_save(); }
            }
            return 0;

        case 42:  /* 所有显示器同时切换 */
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) {
                g_multiAll = (SendMessage(g_chkMulti, BM_GETCHECK, 0, 0) == BST_CHECKED);
                g_settingsDirty = TRUE; settings_save();
            }
            return 0;

        case 4:   /* 间隔(秒) 输入框 */
            if (HIWORD(wp) == EN_CHANGE) g_settingsDirty = TRUE; settings_save();
            return 0;

        case 61:  /* 暂停 / 继续 */
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) toggle_pause(hwnd);
            return 0;

        case 44:  /* 撑满 / 还原 */
            if (g_pseudoMax) {
                g_pseudoMax = FALSE;
                SetWindowPos(hwnd, NULL, g_preMaxRect.left, g_preMaxRect.top,
                             g_preMaxRect.right - g_preMaxRect.left,
                             g_preMaxRect.bottom - g_preMaxRect.top,
                             SWP_NOZORDER | SWP_NOACTIVATE);
                clamp_window(hwnd);
                layout_all(hwnd);
            } else {
                GetWindowRect(hwnd, &g_preMaxRect);
                g_pseudoMax = TRUE;
                apply_pseudo_max(hwnd);
            }
            sync_max_button();
            return 0;

        case 45:  /* HDR 开/关：唯一能由程序改变链路位深的开关 */
            if (!g_ep.acValid) {
                set_status_line(0, _T("未取到链路色彩信息，无法切换 HDR。"));
                break;
            }
            if (!g_ep.acSupported) {
                set_status_line(0, _T("当前显示器/驱动不支持高级颜色(HDR)：8bit/10bit 无法由程序切换。"));
                break;
            }
            {
                BOOL want = g_ep.acEnabled ? FALSE : TRUE;
                BOOL ok = fmt_set_hdr(want, 10);
                if (ok) {
                    set_status_line(0, want
                        ? _T("已开启 HDR/高级颜色（链路变为 10bit）。")
                        : _T("已关闭 HDR/高级颜色（链路回到 8bit）。"));
                } else if (g_ep.acValid && (g_ep.acEnabled ? TRUE : FALSE) == want) {
                    set_status_line(0, _T("HDR 状态已更新。"));
                } else {
                    /* 请求被接受但链路没变：常见于线材/显示器只支持 8bit，
                       或显卡驱动拒绝（此时 Win 设置里也开不了） */
                    set_status_line(0, want
                        ? _T("HDR 未能开启：显示器/线材/驱动不支持 10bit（Win 设置里同样开不了）。")
                        : _T("HDR 未能关闭：请稍后重试，或在 Windows 显示设置里手动关闭。"));
                }
                /* 不管成功失败都要重刷报告 + 按钮文字：按钮文字直接读 g_ep，
                   不刷新就会停在旧状态（用户看到的就是"点了没反应"）。 */
                edid_check(); show_report(); update_status();
            }
            return 0;

        case 2: start_loop(hwnd); return 0;

        case 3:  /* 停止并恢复：循环中=停循环；非循环但有手动切换=切回原模式 */
            if (g_looping) stop_loop(hwnd);
            else if (g_manPrevValid) restore_manual_mode(hwnd);
            return 0;
        case 60:  /* F5：强制重新枚举 + 重填 + 重绘（界面没画出来时按一下就恢复） */
            if (!g_looping) {
                enum_modes();
                apply_filter();
                fill_list();
                InvalidateRect(hwnd, NULL, TRUE);
                RedrawWindow(hwnd, NULL, NULL,
                             RDW_INVALIDATE | RDW_UPDATENOW | RDW_ALLCHILDREN);
            }
            return 0;

        case 99:  /* ESC 快捷键 */
            if (g_patMode != PAT_OFF || g_patVisible) pattern_close_by_user(hwnd);
            else if (g_looping) stop_loop(hwnd);
            else if (g_manPrevValid) {
                restore_manual_mode(hwnd);
            }
            return 0;

        case 12:  /* 循环策略 */
            if (HIWORD(wp) == CBN_SELCHANGE) {
                int s = (int)SendMessageW(g_cmbStrat, CB_GETCURSEL, 0, 0);
                if (s >= 0) {
                    g_strategy = s;
                    g_settingsDirty = TRUE; settings_save();
                    if (g_looping) { build_plan(); }
                    update_status();
                }
            }
            return 0;

        case 13:  /* 测试画面 */
            if (HIWORD(wp) == CBN_SELCHANGE) {
                int s = (int)SendMessageW(g_cmbPat, CB_GETCURSEL, 0, 0);
                if (s >= 0) { pattern_set_mode(hwnd, s); g_settingsDirty = TRUE; settings_save(); }
            }
            return 0;

        case 43:  /* 跑循环时冻结计数/耗时 */
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) {
                g_freezeCounters = (SendMessage(g_chkFreezeCnt, BM_GETCHECK, 0, 0) == BST_CHECKED);
                g_settingsDirty = TRUE; settings_save();
                update_status();
            }
            return 0;

        case 5:   /* 仅显示 EDID 模式（默认勾选） */
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) {
                g_edidFilter = (SendMessage(g_chkEdid, BM_GETCHECK, 0, 0) == BST_CHECKED);
                g_settingsDirty = TRUE; settings_save();
                snapshot_selection();
                apply_filter(); fill_list(); restore_selection(FALSE);
                edid_check(); show_report();
                update_status(); update_select_all_button();
            }
            return 0;

        case 6:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) {
                HWND btnRe;
                if (g_refreshing || g_looping) return 0;   /* 读取中：忽略一切点击 */
                g_refreshing = TRUE;
                btnRe = GetDlgItem(hwnd, 6); EnableWindow(btnRe, FALSE);
                SetWindowText(btnRe, _T("读取中…"));
                SetCursor(LoadCursor(NULL, IDC_WAIT));
                set_status_line(0, _T("正在读取 EDID，请稍候…"));
                /* 先返回消息循环，让“禁用+读取中”真正绘制生效，再异步读取，
                   期间按钮物理上点不动，从根本上杜绝连点反复刷新 */
                PostMessageW(hwnd, WM_DOREFRESH, 0, 0);
            }
            return 0;

        case 7:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) {
                int n = ListView_GetItemCount(g_list), k, all = (n > 0);
                for (k = 0; k < n; k++)
                    if (!row_checked(k)) { all = 0; break; }
                /* 全部已勾选→清空；否则→全选 */
                for (k = 0; k < n; k++)
                    ListView_SetItemState(g_list, k,
                        INDEXTOSTATEIMAGEMASK(all ? 1 : 2), LVIS_STATEIMAGEMASK);
                snapshot_selection();      /* 立刻记下，后面列表重建时按这个恢复 */
                update_select_all_button();
                update_status();
            }
            return 0;

        case 9:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) export_edid(hwnd);
            return 0;

        case 47:  /* 导出切换日志 CSV */
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) export_apply_log(hwnd);
            return 0;

        case 14:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) reset_stats();
            return 0;

        case 15:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) select_high_refresh();
            return 0;

        case 16:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) {
                edid_check(); show_report();
                if (g_edidSuspect)
                    set_status_line(0,
                        _T("⚠ 读到的 EDID 可能不属于所选显示器：与链路上报的标识/名称不一致，")
                        _T("请点“重新读取 EDID”，或换一台显示器核对。"));
                else
                    set_status_line(0, _T("已按当前 EDID 重新校验，结果见“EDID 检查”页。"));
            }
            return 0;

        case 17:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) {
                TCHAR zp[MAX_PATH];
                export_report(hwnd);
                if (export_zip(zp, MAX_PATH)) {
                    TCHAR msg[MAX_PATH + 160];
                    XSNPRINTF(msg, MAX_PATH + 160,
                              _T("报告已打包（含 txt/html/EDID 二进制/诊断文件）：\r\n\r\n%s\r\n\r\n")
                              _T("可直接把该 zip 发给研发。"), zp);
                    MessageBox(hwnd, msg, _T("报告已打包"), MB_OK | MB_ICONINFORMATION);
                }
            }
            return 0;

        case 30:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) save_baseline(hwnd);
            return 0;

        case 31:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) diff_baseline(hwnd);
            return 0;

        case 32:
            if ((HIWORD(wp) == BN_CLICKED || HIWORD(wp) == 1)) export_html(hwnd);
            return 0;
        }
        return 0;

    case WM_TIMER:
        if (wp == 1) step_loop(hwnd);
        else if (wp == 2) {
            /* 看门狗：循环还在跑、没暂停，但已经超过 3 个间隔没推进
               （定时器被意外杀掉 / 消息被卡住）→ 重新挂上推进定时器。
               避免“跑着跑着突然停在半路”。 */
            DWORD iv = (DWORD)(g_timerSec ? g_timerSec : 7) * 1000u;
            update_status();
            if (g_looping && !g_paused && g_lastStepTick &&
                (GetTickCount() - g_lastStepTick) > iv * 3 + 2000) {
                KillTimer(hwnd, 1);
                SetTimer(hwnd, 1, iv, NULL);
                g_lastStepTick = GetTickCount();
            }
        }
        else if (wp == 3) {                          /* 停留时间内轮换测试画面 */
            if (g_looping && g_patMode != PAT_OFF) pattern_advance(hwnd);
            else KillTimer(hwnd, 3);
           } else if (wp == 4) {                        /* 收起画面左上角提示条 */
               KillTimer(hwnd, 4);
               if (g_testWnd) InvalidateRect(g_testWnd, NULL, TRUE);
        } else if (wp == 8) {                        /* 列表自检 */
            list_selfcheck();
        } else if (wp == 7) {                        /* 设置自动落盘（改动后 2 秒内） */
            if (g_settingsDirty) settings_save();
        } else if (wp == 6) {                        /* 延迟校正全屏测试画面位置 */
            KillTimer(hwnd, 6);
            pattern_reposition();
        } else if (wp == 11) {                       /* stop loop +900ms: verify restored mode */
            DEVMODEA chk;
            KillTimer(hwnd, 11);
            ZeroMemory(&chk, sizeof(chk)); chk.dmSize = sizeof(chk);
            if (g_hasOrig &&
                EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &chk) &&
                (chk.dmPelsWidth != g_origW || chk.dmPelsHeight != g_origH)) {
                if (!restore_mode_retry(sel_dev(), g_origW, g_origH, g_origFreq, g_origBpp))
                    ChangeDisplaySettingsExA(sel_dev(), NULL, NULL, 0, NULL);
                g_sysDpi = get_window_dpi(hwnd);
                apply_layout_dpi(hwnd, compute_layout_dpi(g_sysDpi));
                update_status();
            }
        } else if (wp == 10) {                       /* 启动 400ms 后：摘掉 WS_EX_LAYERED */
            LONG_PTR exs;
            KillTimer(hwnd, 10);
            exs = GetWindowLongPtrW(hwnd, GWL_EXSTYLE);
            if (exs & WS_EX_LAYERED) {
                /* 分层窗口由 DWM 单独合成，拖动/缩放时容易出现“残影”（旧内容留在原地）。
                   只在启动淡入那一帧需要它，之后必须摘掉。 */
                SetWindowLongPtrW(hwnd, GWL_EXSTYLE, exs & ~WS_EX_LAYERED);
                RedrawWindow(hwnd, NULL, NULL,
                             RDW_INVALIDATE | RDW_ALLCHILDREN | RDW_ERASE | RDW_UPDATENOW);
            }
        } else if (wp == 12) {                       /* 空闲跟随：颜色格式/位深/HDR */
            if (!g_looping && !g_refreshing) {
                static int lastEnc = -99, lastBpc = -1, lastHdr = -99, inited = 0;
                int oldEnc = g_fmtEnc, oldBpc = g_fmtBpc, oldHdr = g_fmtHdr;
                fmt_refresh_from_dc();
                /* 只有真的变了才动界面：空闲时链路的编码/位深/HDR 是稳定的，
                   没变就一个像素都不碰（避免无意义的重绘，高速相机拍照时最怕这个）。 */
                if (g_fmtEnc != oldEnc || g_fmtBpc != oldBpc || g_fmtHdr != oldHdr) {
                    sync_hdr_button();
                    refresh_list_text();
                    /* 报告页里也有一行“HDR/高级色彩 … 链路 XXX”，一起跟上 */
                    if (inited && !g_edidFile[0]) { edid_check(); show_report(); }
                }
                inited = 1;
                lastEnc = g_fmtEnc; lastBpc = g_fmtBpc; lastHdr = g_fmtHdr;
            }
        } else if (wp == 5) {                        /* 热插拔防抖：自动重读 EDID */
            KillTimer(hwnd, 5);
            if (!g_looping && !g_refreshing) {
                HWND btnRe5 = GetDlgItem(hwnd, 6);
                /* 关键：这里必须先置 g_refreshing，否则 WM_DOREFRESH 一进来
                   就因 “!g_refreshing” 直接返回 —— 界面提示在重读，实际什么都没做。 */
                g_refreshing = TRUE;
                if (btnRe5) {
                    EnableWindow(btnRe5, FALSE);
                    SetWindowText(btnRe5, _T("读取中…"));
                }
                set_status_line(0, _T("检测到显示器变化，正在自动重读 EDID…"));
                PostMessageW(hwnd, WM_DOREFRESH, 0, 0);
            }
        }
        return 0;

    case WM_DOREFRESH: {
        char keepId[256]; int k2;
        BOOL wantEdid;
        HWND btnRe = GetDlgItem(hwnd, 6);

        if (!g_refreshing) return 0;
        if (g_looping) {
            /* 循环中不重建模式表（会打乱 g_loopOrder 的下标） */
            SetWindowText(btnRe, _T("重新读取EDID(&R)"));
            EnableWindow(btnRe, FALSE);
            g_refreshing = FALSE;
            return 0;
        }   /* 异常重复投递则忽略 */

        keepId[0] = 0;
        if (g_tmonSel >= 0 && g_tmonSel < g_tmonN)
            strncpy(keepId, g_tmon[g_tmonSel].monId, 255);
        wantEdid = g_edidFilter;
        snapshot_selection();

        enumerate_target_monitors();
        SendMessageW(g_combo, CB_RESETCONTENT, 0, 0);
        for (k2 = 0; k2 < g_tmonN; k2++)
            SendMessageW(g_combo, CB_ADDSTRING, 0, (LPARAM)g_tmon[k2].title);
        g_tmonSel = -1;
        for (k2 = 0; k2 < g_tmonN; k2++)
            if (keepId[0] && inst_match(g_tmon[k2].monId, keepId))
                { g_tmonSel = k2; break; }
        if (g_tmonSel < 0)
            for (k2 = 0; k2 < g_tmonN; k2++)
                if (g_tmon[k2].primary) { g_tmonSel = k2; break; }
        if (g_tmonSel < 0 && g_tmonN > 0) g_tmonSel = 0;
        if (g_tmonSel >= 0)
            SendMessageW(g_combo, CB_SETCURSEL, g_tmonSel, 0);

        enum_modes();
        g_edidOk = read_monitor_edid();
        g_edidFilter = wantEdid;      /* 保留用户勾选（EDID 不可用时由 apply_filter 退化处理） */
        if (!g_edidOk)
            set_status_line(0, _T("这台显示器 EDID 读取失败，已临时列出全部模式（勾选保持不变）。"));
        sync_edid_checkbox();
        /* 如果重读后选中的已经不是原来那台（换了显示器/换了接口），
           把上一台的勾选和统计清掉，避免残留 */
        if (g_tmonSel >= 0 && g_tmonSel < g_tmonN) {
            const char *nowId = g_tmon[g_tmonSel].instId[0] ? g_tmon[g_tmonSel].instId
                                                            : g_tmon[g_tmonSel].monId;
            if (keepId[0] && (!nowId || !inst_match(nowId, keepId))) {
                clear_monitor_state();
                wantEdid = g_edidOk;
            }
        }
        apply_filter(); fill_list();
        restore_selection(g_edidOk &&
            g_edidFilter);
        edid_check(); show_report();
        update_status(); update_select_all_button();

        /* 结束前清空残留的重读点击/重复任务，其它控件命令保留 */
        {
            struct { UINT m; WPARAM w; LPARAM l; } stash[64];
            int ns = 0; MSG mm;
            while (PeekMessageW(&mm, hwnd, WM_COMMAND, WM_COMMAND, PM_REMOVE)) {
                if (LOWORD(mm.wParam) == 6) continue;
                if (ns < 64) { stash[ns].m = WM_COMMAND; stash[ns].w = mm.wParam;
                               stash[ns].l = mm.lParam; ns++; }
            }
            while (PeekMessageW(&mm, hwnd, WM_DOREFRESH, WM_DOREFRESH, PM_REMOVE))
                ;
            for (k2 = 0; k2 < ns; k2++)
                PostMessageW(hwnd, stash[k2].m, stash[k2].w, stash[k2].l);
        }
        SetWindowText(btnRe, _T("重新读取EDID(&R)"));
        EnableWindow(btnRe, TRUE); g_refreshing = FALSE;
        return 0; }

    case WM_DPICHANGED: {
        /* 窗口所在显示器 DPI 变了（换屏 / 系统缩放变化） */
        UINT ndpi = (UINT)LOWORD(wp);
        g_sysDpi = ndpi ? ndpi : get_window_dpi(hwnd);
        /* 循环中也要应用：不同分辨率对应的系统缩放可能不同（本机 2K=100%、4K=150%），
           不跟着变就会出现“到 4K 还是 100%”。 */
        apply_layout_dpi(hwnd, compute_layout_dpi(g_sysDpi));
        g_pendingRebuild = FALSE;
        return 0; }

    case WM_DISPLAYCHANGE:
        /* 分辨率（含切到 640x480）变化后：窗口尺寸不变，仅越界时复位位置；
           控件也必须跟着重新摆一遍，否则“窗口变了、控件没变”就是错位 */
        enforce_window_size(hwnd);
        /* 拍照模式（勾了“冻结计数”且在跑循环）：窗口位置绝对不动。
           否则切到比窗口还小的分辨率时 clamp_window 会把窗口挪走，
           相机拍到的画面位置就变了 —— 显示器本身没问题也会被判 NG。 */
        if (!(g_looping && g_freezeCounters))
            clamp_window(hwnd);
        /* 换成比窗口还小的分辨率时：把布局等比缩小，否则会出现控件重叠/错位。
           （以前只在启动和 DPI 变化时算，切分辨率从不重算 —— 这就是低分辨率错位的根因） */
        {
            /* 分辨率变了，系统缩放也可能变：重新读窗口真实 DPI，按它把界面调正 */
            g_sysDpi = get_window_dpi(hwnd);
            if (compute_layout_dpi(g_sysDpi) != g_dpi || !window_fits_workarea(hwnd)) {
                apply_layout_dpi(hwnd, compute_layout_dpi(g_sysDpi));
                update_status();
                return 0;
            }
        }
        layout_all(hwnd);
        ensure_window_matches_scale(hwnd);
        apply_pseudo_max(hwnd);
        if (g_looping) invalidate_bottom_row();   /* 循环中只轻量无效化，避免每次切模式闪一下 */
        else           repaint_bottom_row();
        /* 只在“窗口被小分辨率裁掉过”的情况下记一笔：
           等桌面恢复到能完整显示窗口时再整窗重绘一次。
           平时不做整窗重绘 —— 那样每次切分辨率都会把所有文字重画一遍，
           高速相机正好能抓到那一帧闪烁。 */
        {
            RECT wa, wr; int aw = 0, ah = 0, ww = 0, wh = 0;
            if (SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0)) {
                aw = wa.right - wa.left; ah = wa.bottom - wa.top;
            }
            if (GetWindowRect(hwnd, &wr)) {
                ww = wr.right - wr.left; wh = wr.bottom - wr.top;
            }
            if (aw > 0 && ah > 0 && (ww > aw || wh > ah))
                g_needFullRepaint = TRUE;      /* 被裁过 */
            else if (g_needFullRepaint) {
                g_needFullRepaint = FALSE;
                force_repaint_all(hwnd);       /* 桌面够了，补一次干净的重绘 */
            }
        }
        if (g_patMode != PAT_OFF) SetTimer(hwnd, 6, 450, NULL);   /* 只在有测试画面时校位 */
        update_status();
        return 0;

    case WM_CLOSE:
        stop_loop(hwnd);
        pattern_destroy();
        DestroyWindow(hwnd);
        return 0;

    case WM_DESTROY: {
        int i;
        theme_done();
        if (g_uiFont) { DeleteObject(g_uiFont); g_uiFont = NULL; }
        if (g_monoFont) { DeleteObject(g_monoFont); g_monoFont = NULL; }
        for (i = 0; i < 4; i++)
            if (g_brCheck[i]) { DeleteObject(g_brCheck[i]); g_brCheck[i] = NULL; }
    if (g_brCheck1) { DeleteObject(g_brCheck1); g_brCheck1 = NULL; }
        if (g_gradDc) { DeleteDC(g_gradDc); g_gradDc = NULL; }
        if (g_gradBm) { DeleteObject(g_gradBm); g_gradBm = NULL; }
        settings_save();
        PostQuitMessage(0);
        return 0; }
    }
    return DefWindowProc(hwnd, msg, wp, lp);
}

/* 崩溃/强杀后恢复原始模式：
   循环跑到一半进程被杀，屏幕会停在那个非原始时序（最坏是 640×480）。
   以前只能手动救。这里在“开始循环前”把原始模式写进 settings.ini 的一个字段，
   正常退出/正常停止时清掉；下次启动发现这个字段还在 → 说明上次是异常结束，
   问一句要不要恢复。 */
static void pending_restore_write(DWORD w, DWORD h, DWORD f, DWORD bpp)
{
    if (!w || !h) return;
    g_restorePending = TRUE;
    g_restoreW = w; g_restoreH = h; g_restoreF = f; g_restoreBpp = bpp;
    settings_save();
}

static void pending_restore_clear(void)
{
    if (!g_restorePending) return;
    g_restorePending = FALSE;
    g_restoreW = g_restoreH = g_restoreF = 0;
    settings_save();
}

/* 启动时检查：上次是不是异常结束（restore= 还在） */
static void pending_restore_check(HWND hwnd)
{
    DWORD w, h, f, bpp;
    DEVMODEA cur;
    if (!g_restorePending) return;
    w = g_restoreW; h = g_restoreH; f = g_restoreF; bpp = g_restoreBpp;
    if (!w || !h) { g_restorePending = FALSE; return; }

    ZeroMemory(&cur, sizeof(cur)); cur.dmSize = sizeof(cur);
    if (EnumDisplaySettingsA(sel_dev(), ENUM_CURRENT_SETTINGS, &cur) &&
        cur.dmPelsWidth == w && cur.dmPelsHeight == h &&
        cur.dmDisplayFrequency == f) {
        g_restorePending = FALSE;      /* 已经是原始模式：不需要恢复 */
        return;
    }
    {
        TCHAR msg[460];
        XSNPRINTF(msg, sizeof(msg) / sizeof(TCHAR),
            _T("上次运行似乎异常结束了（循环没正常停止）。\n\n")
            _T("开始循环前的模式是 %lu×%lu @ %luHz，\n")
            _T("现在系统停在别的模式上。\n\n")
            _T("要切回那个模式吗？"),
            (unsigned long)w, (unsigned long)h, (unsigned long)f);
        if (MessageBox(hwnd, msg, _T("恢复原始模式"),
                       MB_YESNO | MB_ICONQUESTION) == IDYES) {
            DEVMODEA dm;
            ZeroMemory(&dm, sizeof(dm)); dm.dmSize = sizeof(dm);
            dm.dmFields = DM_BITSPERPEL | DM_PELSWIDTH | DM_PELSHEIGHT | DM_DISPLAYFREQUENCY;
            dm.dmBitsPerPel = bpp ? bpp : 32;
            dm.dmPelsWidth = w; dm.dmPelsHeight = h; dm.dmDisplayFrequency = f;
            ChangeDisplaySettingsExA(sel_dev(), &dm, NULL, 0, NULL);
        }
    }
    g_restorePending = FALSE;
    settings_save();
}

int WINAPI wWinMain(HINSTANCE hInst, HINSTANCE hPrev, LPWSTR cmd, int show)
{
    WNDCLASS wc; HWND hwnd; MSG msg; INITCOMMONCONTROLSEX icc; HACCEL hAcc;
    HICON hIcon = NULL;
    (void)hPrev;

    /* --diag-edid：只做 EDID 读取诊断并写出文件，用于远程排查“读错显示器” */
    if (cmd && wcsstr(cmd, L"--diag-edid")) {
        edid_diag_dump(NULL);
        return 0;
    }

    /* 单实例：两个实例会互相抢显示模式，循环测试结果也会乱。
       互斥名带 exe 文件名后缀，正式版与自检版（QA）可同时运行；--multi 可显式绕过。 */
    if (!(cmd && wcsstr(cmd, L"--multi"))) {
        TCHAR mtx[160], *base;
        GetModuleFileNameW(NULL, mtx, 160);
        base = _tcsrchr(mtx, _T('\\'));
        base = base ? base + 1 : mtx;
        {
            TCHAR name[200];
            XSNPRINTF(name, 200, _T("Local\\AutoTiming32_%s"), base);
            g_hMutex = CreateMutexW(NULL, FALSE, name);
            if (g_hMutex && GetLastError() == ERROR_ALREADY_EXISTS) {
                HWND hOld = FindWindowW(_T("AutoTiming32Wnd"), NULL);
                if (hOld) {
                    if (IsIconic(hOld)) ShowWindow(hOld, SW_RESTORE);
                    SetForegroundWindow(hOld);
                }
                return 0;                 /* 已有实例：前置它并退出 */
            }
        }
    }

    ZeroMemory(&icc, sizeof(icc));
    icc.dwSize = sizeof(icc);
    icc.dwICC = ICC_LISTVIEW_CLASSES | ICC_TAB_CLASSES | ICC_BAR_CLASSES;
    InitCommonControlsEx(&icc);

    srand((unsigned)GetTickCount());
    theme_init();                  /* 浅色底刷子：RegisterClass 之前必须先建好 */

    ZeroMemory(&wc, sizeof(wc));
    wc.style = CS_HREDRAW | CS_VREDRAW;
    wc.lpfnWndProc = WndProc;
    wc.hInstance = hInst;
    wc.hCursor = LoadCursor(NULL, IDC_ARROW);
    wc.hIcon = LoadIconW(hInst, MAKEINTRESOURCEW(1));
    wc.hbrBackground = g_bgBrush ? g_bgBrush : (HBRUSH)(COLOR_BTNFACE + 1);
    wc.lpszClassName = _T("AutoTiming32Wnd");
    RegisterClass(&wc);

    SetUnhandledExceptionFilter(crash_filter);   /* 崩溃留痕 */
    settings_load();               /* 间隔/策略/测试画面/缩放/冻结：沿用上次 */
    g_sysDpi = get_system_dpi();
    g_dpi = compute_layout_dpi(g_sysDpi);

    /* 公司规则文件：--rules <文件>，或程序目录下 rules.json 自动载入 */
    rules_autoload(cmd);

    /* --scale N：强制界面比例（N=100 等价于 100% 缩放）；默认跟随显示器 DPI，
       这样 4K/5K 高缩放屏上不会变成蚂蚁字。 */
    if (cmd && wcsstr(cmd, L"--adlx")) g_adlxOptIn = TRUE;   /* 显式开启 AMD ADLX 探测 */
    if (cmd) {
        const WCHAR *sc = wcsstr(cmd, L"--scale");
        if (sc) {
            int v = _wtoi(sc + 7);
            if (v >= 60 && v <= 400) g_scalePct = v;
        }
    }

    /* 命令行给了 EDID 文件时（AutoTiming32.exe xxx.bin），对该文件做校验。
       只取第一个参数：其它开关（--scale/--rules/--multi）不能混进来当路径。 */
    if (cmd && *cmd) {
        TCHAR fp[MAX_PATH];
        const TCHAR *p = cmd;
        size_t n = 0;
        while (*p == _T(' ') || *p == _T('\t')) p++;
        if (*p == _T('"')) {
            p++;
            while (*p && *p != _T('"') && n + 1 < MAX_PATH) fp[n++] = *p++;
        } else {
            while (*p && *p != _T(' ') && *p != _T('\t') && n + 1 < MAX_PATH) fp[n++] = *p++;
        }
        fp[n] = 0;
        if (fp[0] && fp[0] != _T('-') &&
            GetFileAttributesW(fp) != INVALID_FILE_ATTRIBUTES && edid_load_file(fp))
            XSNPRINTF(g_edidFile, MAX_PATH, _T("%s"), fp);
    }

    {
        int outW, outH;
        window_size_for_layout(NULL, &outW, &outH);
        /* 注意：这里不能用 WS_EX_COMPOSITED —— 实测它会把这个 ListView 画成空白
           （ListView 自己走内存 DC 绘制，和整窗离屏合成冲突），
           防闪烁改由 WM_ERASEBKGND + 批量重绘 + 文本去重来保证。 */
        hwnd = CreateWindowExW(WS_EX_LAYERED, wc.lpszClassName,
                            APP_TITLE,
                            WIN_STYLE,
                            CW_USEDEFAULT, CW_USEDEFAULT, outW, outH,
                            NULL, NULL, hInst, NULL);
    }
    if (!hwnd) return 0;
    {
        HICON hSm = (HICON)LoadImageW(hInst, MAKEINTRESOURCEW(1), IMAGE_ICON,
                                      GetSystemMetrics(SM_CXSMICON),
                                      GetSystemMetrics(SM_CYSMICON), LR_SHARED);
        if (hSm) SendMessageW(hwnd, WM_SETICON, ICON_SMALL, (LPARAM)hSm);
        hIcon = (HICON)SendMessageW(hwnd, WM_GETICON, ICON_BIG, 0);
        (void)hIcon;
    }
    /* 数据就绪门：窗口一旦可见，画面就必须是“完整”的。
       实测过：如果直接显示，会出现“窗口已可见但列表 0 项”的 200~300ms，
       相机的开机抓拍正好会拍到这种半成品。这里在显示前把模式表补齐
       （最多等 800ms；实在读不到也照常显示，不会卡住）。 */
    {
        DWORD t0 = GetTickCount();
        int guard = 0;
        while (g_list && ListView_GetItemCount(g_list) == 0 &&
               GetTickCount() - t0 < 800) {
            enum_modes();
            apply_filter();
            fill_list();
            if (ListView_GetItemCount(g_list) > 0) break;
            Sleep(60);
            if (++guard > 20) break;
        }
        update_status();            /* 状态行跟着补一次，别显示旧的 0 */
        update_select_all_button();
    }
    /* 先把整窗（含全部子控件）在“还没显示”的状态下画出来，再显示。
       这样第一帧就是完整的：不会出现“窗口已可见、但某些控件还是空白”的瞬间。
       反过来的顺序（先 ShowWindow 再补画）会让相机有机会拍到半成品。 */
    clamp_window(hwnd);
    /* 显示（此时 alpha=0，屏幕上完全看不见）→ 把整窗连子控件画完整 → 一次性变不透明。
       屏幕上第一次出现的就是完整画面。 */
    ShowWindow(hwnd, show);
    UpdateWindow(hwnd);
    RedrawWindow(hwnd, NULL, NULL,
                 RDW_INVALIDATE | RDW_ALLCHILDREN | RDW_ERASE | RDW_UPDATENOW);
    SetLayeredWindowAttributes(hwnd, 0, 255, LWA_ALPHA);
    UpdateWindow(hwnd);
    SetTimer(hwnd, 10, 400, NULL);   /* 400ms 后摘掉分层样式（见 WM_TIMER） */

    /* 上次是不是异常结束（循环跑到一半被杀/崩溃）？是就问一句要不要恢复原模式。 */
    pending_restore_check(hwnd);

    if (g_pendingWarn) {
        TCHAR warn[700];
        XSNPRINTF(warn, sizeof(warn) / sizeof(TCHAR),
            _T("未能读取到显示器 EDID（%s）。\n\n")
            _T("可能原因：\n")
            _T("1. 远程桌面 / 虚拟显示器，本身没有 EDID；\n")
            _T("2. 显卡驱动未把 EDID 写入系统；\n")
            _T("3. 权限限制（可右键“以管理员身份运行”后点“重新读取 EDID”）。\n\n")
            _T("当前已改为显示系统全部 32 位模式，其余功能不受影响。"),
            g_edidDiag);
        MessageBox(hwnd, warn, _T("自动切换显示器模式"), MB_OK | MB_ICONINFORMATION);
        g_pendingWarn = FALSE;
    }

    /* 快捷键：L 开始循环 / B 停止并恢复 / A 全选 / R 重读 EDID / E 导出 EDID / ESC 关画面 */
    {
        ACCEL acc[8];
        acc[0].fVirt = FVIRTKEY; acc[0].key = 'L'; acc[0].cmd = 2;
        acc[1].fVirt = FVIRTKEY; acc[1].key = 'B'; acc[1].cmd = 3;
        acc[2].fVirt = FVIRTKEY; acc[2].key = 'A'; acc[2].cmd = 7;
        acc[3].fVirt = FVIRTKEY; acc[3].key = 'R'; acc[3].cmd = 6;
        acc[4].fVirt = FVIRTKEY; acc[4].key = 'E'; acc[4].cmd = 16;
        acc[5].fVirt = FVIRTKEY; acc[5].key = VK_ESCAPE; acc[5].cmd = 99;
        acc[6].fVirt = FVIRTKEY; acc[6].key = VK_F5; acc[6].cmd = 60;   /* 强制刷新列表 */
        acc[7].fVirt = FVIRTKEY; acc[7].key = 'P';    acc[7].cmd = 61;   /* 暂停/继续 */
        hAcc = CreateAcceleratorTableW(acc, 8);
    }

    while (GetMessage(&msg, NULL, 0, 0)) {
        if (!hAcc || !TranslateAcceleratorW(hwnd, hAcc, &msg)) {
            TranslateMessage(&msg);
            DispatchMessage(&msg);
        }
    }
    if (hAcc) DestroyAcceleratorTable(hAcc);
    return (int)msg.wParam;
}

