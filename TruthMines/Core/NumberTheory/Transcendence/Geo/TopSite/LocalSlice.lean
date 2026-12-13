-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Adapt the module and namespace hierarchy to the shared arithmetic library.
module

public import TruthMines.Core.NumberTheory.Transcendence.Geo.TopSite.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Topos.Pull
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Topos.GodData
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Topos.SiteTower
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Slice lemmas on topological spaces: specification

For an arrow identifying coefficients along a local homeomorphism, the maps on
Godement data are also bijective. Hence if a piece identifies the spaces of points
of two sheaves, the induced map on cochains is bijective as well.
-/

public section

namespace TruthMines.Core.NumberTheory.Transcendence.TopSite

universe a b

class LocalSlice : Prop where
  dataMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : CxSh.{0,a} (TopSite X)} {B : CxSh.{0,b} (TopSite Y)} (u : A.Arrow B)
    (he : IsLocalHomeomorph (u.base : Y → X)) (hu : u.IsPull)
    (p : Y) (i : ℤ) :
    Function.Bijective (u.dataMap p i)
  onCochains {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : CxSh.{0,a} (TopSite X)} {B : CxSh.{0,b} (TopSite Y)} (u : A.Arrow B)
    (he : IsLocalHomeomorph (u.base : Y → X)) (hu : u.IsPull)
    {U : Sh.{0,0} (TopSite X)} {V : Sh.{0,0} (TopSite Y)}
    (k : Sh.Piece u.base U V) (hb : Function.Bijective k.total)
    (i : ℤ) :
    Function.Bijective ((u.onCochains k).f i)

end TruthMines.Core.NumberTheory.Transcendence.TopSite
