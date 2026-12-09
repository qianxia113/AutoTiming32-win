## AutoTiming32 v7.12.2 · Windows 版

显示器时序（分辨率 × 刷新率）自动切换与 EDID 校验工具，免安装单文件 exe。

### 下载

| 文件 | 说明 |
|---|---|
| `AutoTiming32_v7.12.2_release.zip` | 发布包：exe + 使用说明与更新记录.md + main.c 源码 |
| `AutoTiming32.exe` | 单独的可执行文件（32 位，Win7 SP1 及以上） |

### 快速开始

1. 解压后双击 `AutoTiming32.exe`（同目录会生成 `settings.ini` 记住设置）
2. 顶部选显示器 → 点「重新读取EDID」
3. 勾选要测的时序 → 点「开始循环(&L)」
4. 停止：点「停止并恢复(&B)」或按 ESC（会切回循环开始前的模式）

### 本版变化

- **备注列颜色编码改为全称**：`YCbCr444` / `YCbCr422` / `YCbCr420`，不再只写 `444`/`422`/`420`，避免理解歧义
- 核对并确认 `DISPLAYCONFIG` 颜色编码枚举映射正确（`0=RGB 1=YCbCr444 2=YCbCr422 3=YCbCr420`）
- 实测 `YCbCr444 10bit·HDR` 备注宽度 112px，备注列可用 221px，不再截断

完整历史见仓库内 `使用说明与更新记录.md`。

### 能力边界

- Windows 没有可靠的公开接口真正切换位深（8bit/10bit），本工具只**显示**当前位深。早期版本的「位深展开」因无法真正生效且会误开 HDR，已在 v7.12.0 移除。
- 颜色格式（RGB / YCbCr444/422/420）由驱动与显示器协商，工具只读取、不强制切换。
- HDR 状态取自 `DISPLAYCONFIG_GET_ADVANCED_COLOR_INFO_2` 的 `activeColorMode`（`2 = HDR`），这是唯一正确来源；不会因为「是 10bit」就误标 HDR。

### 构建

只依赖 zig 0.13.0，无需 Visual Studio：

```bash
ZIG=/path/to/zig.exe bash build.sh
# 输出 dist/AutoTiming32.exe
```

详见 README。
