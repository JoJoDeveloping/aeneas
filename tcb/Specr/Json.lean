import Lean.Data.Json
import Specr.Collections

namespace Specr

open Lean

/-- Serialize/deserialize `UInt8` as JSON integer `0..255` (absent from Lean 4.35 stdlib). -/
instance : ToJson UInt8 where
  toJson b := toJson b.toNat

instance : FromJson UInt8 where
  fromJson? j := do
    let n ← fromJson? (α := Nat) j
    if n < 256 then
      return UInt8.ofNat n
    else
      throw s!"UInt8 out of range: {n}"

/-- Serialize/deserialize `UInt32` as JSON integer `0..2^32-1` (absent from Lean 4.35 stdlib). -/
instance : ToJson UInt32 where
  toJson x := toJson x.toNat

instance : FromJson UInt32 where
  fromJson? j := do
    let n ← fromJson? (α := Nat) j
    if n < 2^32 then
      return UInt32.ofNat n
    else
      throw s!"UInt32 out of range: {n}"

deriving instance FromJson, ToJson for Signedness
deriving instance FromJson, ToJson for Mutability
deriving instance FromJson, ToJson for Endianness

/-- `Name` serializes transparently as a bare `UInt32` JSON number (`libspecr::serde::newtypes`). -/
instance : ToJson Name where
  toJson n := toJson n.raw

instance : FromJson Name where
  fromJson? j := do
    let raw ← fromJson? (α := UInt32) j
    return ⟨raw⟩

/-- `Size` serializes as a non-negative JSON number representing bytes. -/
instance : ToJson Size where
  toJson s := toJson s.bytes

instance : FromJson Size where
  fromJson? j := do
    let i ← fromJson? (α := Int) j
    match Size.fromBytes i with
    | some s => return s
    | none => throw s!"invalid Size: {i}"

/-- `Align` serializes as a JSON power-of-two number representing bytes. -/
instance : ToJson Align where
  toJson a := toJson a.bytes

instance : FromJson Align where
  fromJson? j := do
    let i ← fromJson? (α := Int) j
    match Align.fromBytes i with
    | some a => return a
    | none => throw s!"invalid Align: {i}"

/-- `SpecSet` serializes transparently as a JSON array of elements. -/
instance {K : Type} [ToJson K] : ToJson (SpecSet K) where
  toJson s := toJson s.elements

instance {K : Type} [Ord K] [FromJson K] : FromJson (SpecSet K) where
  fromJson? j := do
    let xs ← fromJson? (α := List K) j
    return SpecSet.ofList xs

/-- `SpecMap` serializes as a JSON array of `[key, value]` pairs (`libspecr::serde::essentials`),
canonicalizing entries on deserialization and rejecting duplicate keys. -/
instance {K V : Type} [ToJson K] [ToJson V] : ToJson (SpecMap K V) where
  toJson m := toJson m.entries

instance {K V : Type} [Ord K] [FromJson K] [FromJson V] : FromJson (SpecMap K V) where
  fromJson? j := do
    let pairs ← fromJson? (α := List (K × V)) j
    match SpecMap.fromListChecked? pairs with
    | some m => return m
    | none => throw "duplicate key in SpecMap JSON"

end Specr
