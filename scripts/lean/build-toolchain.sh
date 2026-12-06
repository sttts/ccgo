#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
destination=$1
commit=$(node -p "JSON.parse(require('fs').readFileSync('$root/web/lean-runtime.json')).leanCommit")
recipe=$(node -p "JSON.parse(require('fs').readFileSync('$root/web/lean-runtime.json')).recipeCommit")
repository=$(node -p "JSON.parse(require('fs').readFileSync('$root/web/lean-mathlib.json')).leanRepository")
source_dir="$destination/source"
mkdir -p "$destination"
git clone --no-checkout --filter=blob:none "$repository" "$source_dir"
git -C "$source_dir" checkout --detach "$recipe"

# Both bootstrap and final compiler use the browser's pointer width and allocator.
export PKG_CONFIG_LIBDIR=/usr/lib/i386-linux-gnu/pkgconfig:/usr/share/pkgconfig
flags='-m32 -msse2 -mfpmath=sse'
options=(-DUSE_MIMALLOC=OFF -DCHECK_OLEAN_VERSION=ON "-DLEAN_GITHASH_OVERRIDE=$commit")
for prefix in '' STAGE0_; do
  options+=("-D${prefix}USE_GMP=OFF" "-D${prefix}MMAP=OFF")
  options+=("-D${prefix}CMAKE_C_COMPILER=clang" "-D${prefix}CMAKE_CXX_COMPILER=clang++")
  options+=("-D${prefix}LEAN_EXTRA_CXX_FLAGS=$flags" "-D${prefix}LEANC_OPTS=$flags")
  options+=("-D${prefix}LEANC_EXTRA_CC_FLAGS=$flags" "-D${prefix}LEAN_EXTRA_LINKER_FLAGS=-m32")
  options+=("-D${prefix}CMAKE_LIBRARY_PATH=/usr/lib/i386-linux-gnu/")
done
cmake -S "$source_dir" -B "$source_dir/build" --preset release "${options[@]}"
cmake --build "$source_dir/build" --target stage1 -j "$(nproc)"
cp -a "$source_dir/build/stage1" "$destination/toolchain"
test "$("$destination/toolchain/bin/lean" --githash)" = "$commit"
file "$destination/toolchain/bin/lean" | grep 'ELF 32-bit'
