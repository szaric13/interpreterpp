# Lox interpreter in C

A bytecode interpreter for the Lox language, written for the Programming Languages and Compilers course at RAF, Belgrade.
It follows the design of `clox` from Robert Nystrom's book [Crafting Interpreters](https://craftinginterpreters.com).

## How it works

```mermaid
flowchart LR
    Source --> Scanner --> Compiler -->|bytecode| VM["Virtual machine"]
    GC["Garbage collector"] --- VM
```

- **Scanner** (`scanner.c`) turns source code into tokens.
- **Compiler** (`compiler.c`) parses the tokens and writes bytecode in a single pass.
- **Virtual machine** (`vm.c`) runs the bytecode on a stack.
- **Garbage collector** (`memory.c`) frees unused objects with mark and sweep.

The language has variables, conditions, loops, functions, closures, classes and inheritance.

## Run it

You need a C compiler.

```bash
gcc -O2 -o lox interpreter/*.c
./lox                 # interactive
./lox examples/closures.lox
```

## Example

```js
fun counter() {
  var i = 0;
  fun next() {
    i = i + 1;
    return i;
  }
  return next;
}

var next = counter();
next();
print next(); // 2
```

To see the bytecode, the execution or the garbage collector at work, uncomment the `DEBUG_` lines in
[`common.h`](interpreter/common.h).
