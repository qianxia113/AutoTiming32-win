#!/bin/bash
# AutoTiming32 构建脚本（Windows / MinGW 或 Git Bash）
#
# 用法：
#   ZIG=/path/to/zig.exe bash build.sh            # 输出到 dist/AutoTiming32.exe
#   bash build.sh main.c dist/AutoTiming32.exe
#
# 依赖：zig 0.13.0（自带 MinGW 交叉编译环境，无需安装 MSVC）
#   https://ziglang.org/download/0.13.0/zig-windows-x86_64-0.13.0.zip
#
set -e

HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"

ZIG="${ZIG:-zig}"
SRC="${1:-main.c}"
OUT="${2:-dist/AutoTiming32.exe}"
RES="build/app.res"

mkdir -p "$(dirname "$OUT")"

# ---------- 1. 编译资源（图标 + manifest + 版本信息）----------
# 注意：Git Bash 会把 /fo 之类的参数当成路径去转换，必须关掉参数转换，
# 否则 zig rc 会报 "unable to open ... /fo"。
if command -v cygpath >/dev/null 2>&1; then
    export MSYS2_ARG_CONV_EXCL="*"
fi
if [ ! -f "$RES" ] || [ "build/app.rc" -nt "$RES" ]; then
    echo "[1/2] 编译资源 build/app.rc -> $RES"
    "$ZIG" rc /fo "$RES" build/app.rc
else
    echo "[1/2] 复用已有资源 $RES"
fi

# ---------- 2. 编译主程序 ----------
# 两个关键点：
#   * zig 会忽略 -mwindows（只提示 unused during compilation），生成的 PE
#     子系统仍是 3=CONSOLE，双击会多弹一个黑框；
#     必须显式 -Wl,--subsystem,windows 把子系统改成 2=GUI。
#   * -municode 让 wWinMain 成为入口点。
echo "[2/2] 编译 $SRC -> $OUT"
"$ZIG" cc -target x86-windows-gnu -O2 -municode -mwindows -Wl,--subsystem,windows \
    -o "$OUT" "$SRC" "$RES" \
    -lcomctl32 -lsetupapi -lole32 -loleaut32 -luuid -ld3d9 -lshlwapi \
    -lgdi32 -luser32 -lcomdlg32 -ladvapi32 -lshell32 -ldwmapi -ldxva2 -lmsimg32

# 清理 zig 顺带产生的调试符号
rm -f "${OUT%.exe}.pdb"

echo "BUILD OK: $OUT"
ls -la "$OUT"
