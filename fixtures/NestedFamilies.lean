-- Lean 4.35.0, lean4export NDJSON 3.1.0.
import Lean

inductive ArrayTree where
  | node : Array ArrayTree → ArrayTree

inductive WrappedTree where
  | node : List (Array WrappedTree) → WrappedTree

theorem arrayIdentity (t : ArrayTree) : t = t := rfl

theorem wrappedConstructor (children : List (Array WrappedTree)) :
  WrappedTree.node children = WrappedTree.node children := rfl

theorem syntaxIdentity (s : Lean.Syntax) : s = s := rfl

theorem nestedElimination (t : ArrayTree) : True := by
  cases t with
  | node _ => trivial
