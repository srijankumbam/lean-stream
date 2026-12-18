#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Include every library file, even modules not yet imported by StreamLib.lean.
files=$(find StreamLib -type f -name '*.lean' | sort)
modules=(StreamLib)
while IFS= read -r file; do
    [[ -n "$file" ]] || continue
    module=${file%.lean}
    modules+=("${module//\//.}")
done <<< "$files"

targets=()
for module in "${modules[@]}"; do
    targets+=("+$module")
done
lake build --wfail "${targets[@]}"

# Generate the complete import header beside the helper. Using a file avoids
# stdin pipe inheritance issues with native Windows executables.
input=$(mktemp scripts/CheckAxiomsInputXXXXXX.lean)
trap 'rm -f -- "$input"' EXIT
{
    for module in "${modules[@]}"; do
        printf 'import %s\n' "$module"
    done
    cat scripts/CheckAxioms.lean
} > "$input"
lake env lean -DwarningAsError=true "$input"
