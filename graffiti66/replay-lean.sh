#!/usr/bin/env bash
set -euo pipefail

src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT

cd -- "${1:-.}"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean=(lake env lean --root="$src" -DautoImplicit=false -DwarningAsError=true)

for module in CycleDeletion DegreeModes Thresholds RandomOrder ForestGluing DeletionCounts CutVertexForest \
    DegreeFourSides ShiXu Suppression CubicStructure SubcubicTriangle Subcubic \
    FrequencyCap LeafCounts ThresholdBridge LeafThreshold FloorMinimum CeilingDense CeilingMinimum \
    Witness10 Witness30 Witness37; do
    "${lean[@]}" -o "$build/$module.olean" "$src/$module.lean"
done
"${lean[@]}" "$src/ExactMinima.lean"
