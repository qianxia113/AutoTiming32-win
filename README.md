# AutoTiming32 · 显示器时序自动切换与 EDID 校验工具（Windows）

给显示器 / 整机做 **时序（分辨率 × 刷新率）自动切换与验证** 的单文件小工具。
面向电竞显示器产线测试、网吧问题复现、画质/稳定性兼容性验证等场景，
特别适合配合 **高速相机** 做自动化拍照采集（内置防闪烁、冻结计数等优化）。

当前版本：**v7.12.3**（exe 版本号 7.12.3.0）

---

## 功能

| 功能 | 说明 |
|---|---|
| 时序列表 | 四列：时序 / EDID来源 / 切换次数（纯数字） / 备注。备注含链路编码·位深·HDR、实际生效值（仅不一致时）、失败原因 |
| 自动循环 | 顺序 / 随机 / 乒乓 / 集中 四种策略，间隔可调（默认 7 秒） |
| 切换校验 | 每次切换后**回读确认**是否真到位；失败在备注列直接写原因 |
| 切换日志 | 导出 CSV（序号/时间/目标/结果/实际生效/返回码），可与相机拍摄帧对时间 |
| 暂停 / 继续 | 循环中随时暂停在当前模式，继续后接着跑 |
| 统计 | 完整循环数、累计切换（只算真切换）、失败次数、用时、覆盖率 |
| EDID 检查 | 报告分栏列出「实际生效 vs EDID 声明」对照、缺失/多余模式、可疑项 |
| 导出 | EDID 原始数据、文本报告、HTML 报告、基线保存/对比、切换日志 |
| 多显示器 | 可勾选「所有屏同时切换」 |
| HDR 开关 | 读取并切换高级颜色（HDR）状态，按钮文字与真实状态一致 |
| 链路信息 | 实时显示当前颜色编码（RGB / YCbCr444 / YCbCr422 / YCbCr420）、位深、HDR |

---

## 快速开始

1. 双击 `dist/AutoTiming32.exe`（免安装，单文件；同目录会生成 `settings.ini` 记住设置）
2. 顶部选 **显示器** → 点「重新读取EDID」确认读到了
3. 勾选要测的时序（或用「全选」/「仅选高刷」）→ 点「开始循环(&L)」

停止：点「停止并恢复(&B)」或按 **ESC**（会切回循环开始前的模式）。

---

## 从源码编译

只依赖 **zig 0.13.0**，不需要装 Visual Studio / MinGW。

```bash
# 1. 下载 zig 0.13.0 并解压，把 zig.exe 加入 PATH，或直接用 ZIG 指定
#    https://ziglang.org/download/0.13.0/zig-windows-x86_64-0.13.0.zip

# 2. 在仓库根目录执行
ZIG=/path/to/zig.exe bash build.sh
# 输出：dist/AutoTiming32.exe
```

`build.sh` 做的两件事：

1. `zig rc` 编译 `build/app.rc`（图标 + manifest + VERSIONINFO）成 `build/app.res`
2. `zig cc` 交叉编译 `main.c`，链接 `app.res` 和系统库

> **坑点（已在脚本里处理）**：zig 会忽略 `-mwindows`，生成的 PE 子系统仍是
> `3 = CONSOLE`，双击会多弹一个黑色 cmd 窗口。必须显式加
> `-Wl,--subsystem,windows` 把子系统改成 `2 = GUI`。

---

## 仓库结构

```
main.c                     单文件 Win32 C 源码（约 10800 行）
build.sh                   构建脚本
build/app.rc               资源定义（图标 / manifest / 版本信息）
build/app.manifest         Common-Controls 6.0 + PerMonitorV2 + asInvoker
build/icon/app.ico         应用图标
dist/AutoTiming32.exe      v7.12.3 已编译可执行文件（32 位，免安装）
使用说明与更新记录.md        完整使用说明 + 逐版本更新记录与根因分析
LICENSE                    MIT
```

---

## 技术要点

- **纯 Win32 C（UNICODE，32 位单文件）**，无第三方运行时依赖，Win7 SP1 及以上可用
- 时序枚举 / 切换：`EnumDisplaySettingsW` + `ChangeDisplaySettingsExW`
- 颜色格式 / 位深 / HDR：`QueryDisplayConfig` + `DisplayConfigGetDeviceInfo`
  - `DISPLAYCONFIG_GET_ADVANCED_COLOR_INFO`（type 9）取 `colorEncoding` / `bitsPerColorChannel`
  - `DISPLAYCONFIG_GET_ADVANCED_COLOR_INFO_2`（type 15，Win11 22000+）取 `activeColorMode`，
    `0 = SDR / 1 = WCG(ACM) / 2 = HDR` —— **这是 HDR 判定的唯一正确来源**
- EDID 读取：`SetupDiGetClassDevs` + 注册表 `EDID` 值
- EDID 解析：基块 DTD / 标准时序 / CTA-861（VIC + DTD + HDMI Forum VSDB）/ DisplayID Type I & VII
- 防闪烁：`WM_ERASEBKGND` 返回 1、`MoveWindow(..., FALSE)` + `WM_SETREDRAW`、
  行指纹比对 + `ListView_RedrawItems` 局部重绘

### 已知能力边界

- **Windows 没有可靠的公开接口真正切换「位深」**（8bit / 10bit）。HDR 开关会连带改动
  位深、亮度、色域，不能用来「凑」10bit。因此本工具只**显示**当前位深，不提供位深切换
  （早期版本曾提供，因无法真正生效且会误开 HDR，已在 v7.12.0 移除）。
- 颜色格式（RGB / YCbCr444 / 422 / 420）由驱动与显示器协商决定，工具只读取、不强制切换。
- macOS 版本能力不同，见另一个仓库 `AutoTiming32-macOS`。

---

## 更新记录

详见 [`使用说明与更新记录.md`](./使用说明与更新记录.md)，按版本从旧到新排列，
每条都写了**用户能感知的变化 + 根因 + 回归实测**。近期：

| 版本 | 主要变化 |
|---|---|
| v7.12.3 | 修「停止并恢复」恢复完按钮不置灰（状态与界面自相矛盾，点了没反应） |
| v7.12.2 | 备注列颜色编码改为全称 `YCbCr444/422/420`（不再只写 `444`） |
| v7.12.1 | 「切换」列只显示纯次数，去掉 `✔` 与 `…` 符号 |
| v7.12.0 | 移除「位深展开」；同一行控件按真实高度中线对齐；备注写 `8bit` 全称；HDR 只按真实状态标记；EDID 解析 6 项修复 |
| v7.11.0 | 列表 5 列 → 4 列，备注列像素预算裁剪，去掉省略号与 `≈` |
| v7.10.0 | 切换四态（OK/SKIP/REJECT/MISMATCH）+ 回读校验、切换日志 CSV、配置回落 `%APPDATA%` |
| v7.9.10 | 颜色格式识别修正（行指纹并入备注内容 + 1.5s 空闲跟随定时器） |
| v7.9.9 | 修复双击多弹 cmd 窗口（PE 子系统）；修复 HDR 按钮文字与实际状态不一致 |

---

## License

MIT，见 [LICENSE](./LICENSE)。
