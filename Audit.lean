import Conjugacy
import Lean

open Lean

#print Jack.SG
#print Jack.AtMost
#print Jack.Size
#print Jack.H
#print Jack.ideals
#print Jack.G
#print Jack.Subgroup
#print Jack.IdOn
#print Jack.U
#print Jack.N
#print Jack.NOne
#print Jack.O
#print Jack.PPlus
#print Jack.PStar
#print Jack.Tr
#print Jack.TrOne
#print Jack.posPower
#print Jack.IdemPower
#print Jack.Epigroup
#print Jack.Through
#print Jack.Threshold
#print Jack.C
#print Jack.FO.uForm
#print Jack.FO.hForm
#print Jack.FO.zeroForm
#print Jack.FO.cForm
#print Jack.LeftZero
#print Jack.CountL
#print Jack.Guard
#print Jack.A
#print Jack.FO.familyForm
#print Jack.Antichain
#print Jack.Answers93

/- Adjoin.lean -/
#check Jack.Adjoin.identity
#print axioms Jack.Adjoin.identity
#check Jack.Adjoin.product_some
#print axioms Jack.Adjoin.product_some
#check Jack.Adjoin.power_some
#print axioms Jack.Adjoin.power_some
#check Jack.Adjoin.idem_some
#print axioms Jack.Adjoin.idem_some
#check Jack.tr_adjoin
#print axioms Jack.tr_adjoin
#check Jack.n_adjoin
#print axioms Jack.n_adjoin
#check Jack.n_internal
#print axioms Jack.n_internal
#check Jack.u_n
#print axioms Jack.u_n
#check Jack.n_pstar
#print axioms Jack.n_pstar
#check Jack.g_n
#print axioms Jack.g_n

/- Antichain.lean -/
#check Jack.A_subset
#print axioms Jack.A_subset
#check Jack.A_equiv
#print axioms Jack.A_equiv
#check Jack.A_group
#print axioms Jack.A_group
#check Jack.A_separates
#print axioms Jack.A_separates
#check Jack.FO.family_iff
#print axioms Jack.FO.family_iff
#check Jack.A_solves
#print axioms Jack.A_solves
#check Jack.problem716
#print axioms Jack.problem716

/- Basic.lean -/
#check Jack.Size.atMost
#print axioms Jack.Size.atMost

/- Blocks.lean -/
#check Jack.units_of_H
#print axioms Jack.units_of_H
#check Jack.low_of_separate
#print axioms Jack.low_of_separate
#check Jack.Pair.factors
#print axioms Jack.Pair.factors
#check Jack.Pair.outside
#print axioms Jack.Pair.outside
#check Jack.Pair.disjoint
#print axioms Jack.Pair.disjoint
#check Jack.Pair.fresh
#print axioms Jack.Pair.fresh
#check Jack.Pair.base
#print axioms Jack.Pair.base
#check Jack.Pair.five
#print axioms Jack.Pair.five

/- Conventions.lean -/
#check Jack.plus_star
#print axioms Jack.plus_star
#check Jack.star_iff
#print axioms Jack.star_iff
#check Jack.star_extension
#print axioms Jack.star_extension
#check Jack.units_monoid
#print axioms Jack.units_monoid
#check Jack.units_without_identity
#print axioms Jack.units_without_identity
#check Jack.NullPair.size
#print axioms Jack.NullPair.size
#check Jack.NullPair.missing
#print axioms Jack.NullPair.missing
#check Jack.positive_threshold
#print axioms Jack.positive_threshold
#check Jack.positive_distinct_threshold
#print axioms Jack.positive_distinct_threshold

/- Count.lean -/
#check Jack.FO.count_iff
#print axioms Jack.FO.count_iff

/- CountDefs.lean -/

/- Factor.lean -/
#check Jack.factor_fixed
#print axioms Jack.factor_fixed

/- Five.lean -/
#check Jack.Five.size
#print axioms Jack.Five.size
#check Jack.Five.related
#print axioms Jack.Five.related
#check Jack.Five.outside
#print axioms Jack.Five.outside
#check Jack.tr_five
#print axioms Jack.tr_five

/- Layers.lean -/
#check Jack.count_unique
#print axioms Jack.count_unique
#check Jack.layer_count
#print axioms Jack.layer_count
#check Jack.seven_count
#print axioms Jack.seven_count

/- Otto.lean -/
#check Jack.otto_small
#print axioms Jack.otto_small
#check Jack.Three.size
#print axioms Jack.Three.size
#check Jack.Three.outside
#print axioms Jack.Three.outside
#check Jack.otto_three
#print axioms Jack.otto_three

/- Refinement.lean -/
#check Jack.Layered.identity
#print axioms Jack.Layered.identity
#check Jack.Layered.related
#print axioms Jack.Layered.related
#check Jack.Layered.outside
#print axioms Jack.Layered.outside
#check Jack.Layered.seven
#print axioms Jack.Layered.seven
#check Jack.Layered.eight
#print axioms Jack.Layered.eight
#check Jack.Layered.zero_seven
#print axioms Jack.Layered.zero_seven
#check Jack.Layered.no_zero_eight
#print axioms Jack.Layered.no_zero_eight
#check Jack.Layered.strict
#print axioms Jack.Layered.strict
#check Jack.forward_seven
#print axioms Jack.forward_seven
#check Jack.strict_seven
#print axioms Jack.strict_seven
#check Jack.distinct_eight
#print axioms Jack.distinct_eight
#check Jack.FO.interpret
#print axioms Jack.FO.interpret
#check Jack.C_subset
#print axioms Jack.C_subset
#check Jack.absorbing_group
#print axioms Jack.absorbing_group
#check Jack.C_equiv
#print axioms Jack.C_equiv
#check Jack.C_group
#print axioms Jack.C_group
#check Jack.problem93
#print axioms Jack.problem93

/- Relations.lean -/
#check Jack.H.symm
#print axioms Jack.H.symm
#check Jack.H.trans
#print axioms Jack.H.trans
#check Jack.U.symm
#print axioms Jack.U.symm
#check Jack.U.trans
#print axioms Jack.U.trans
#check Jack.U_H_equiv
#print axioms Jack.U_H_equiv
#check Jack.group_iff
#print axioms Jack.group_iff

/- Results.lean -/
#check Jack.h_ideals
#print axioms Jack.h_ideals
#check Jack.finite_epi
#print axioms Jack.finite_epi
#check Jack.natural_small
#print axioms Jack.natural_small
#check Jack.unit_small
#print axioms Jack.unit_small
#check Jack.simultaneous_seven
#print axioms Jack.simultaneous_seven
#check Jack.threshold_o
#print axioms Jack.threshold_o
#check Jack.threshold_tr
#print axioms Jack.threshold_tr
#check Jack.threshold_pstar
#print axioms Jack.threshold_pstar
#check Jack.threshold_n
#print axioms Jack.threshold_n
#check Jack.threshold_u
#print axioms Jack.threshold_u
#check Jack.problem91
#print axioms Jack.problem91
#check Jack.below_thirteen
#print axioms Jack.below_thirteen
#check Jack.reverse_threshold
#print axioms Jack.reverse_threshold
#check Jack.problem92
#print axioms Jack.problem92
#check Jack.trace_primary_threshold
#print axioms Jack.trace_primary_threshold

/- Return.lean -/
#check Jack.square_return
#print axioms Jack.square_return

/- Reverse.lean -/
#check Jack.subgroup_H
#print axioms Jack.subgroup_H
#check Jack.reverse_small
#print axioms Jack.reverse_small
#check Jack.Triangle.card
#print axioms Jack.Triangle.card
#check Jack.Triangle.global
#print axioms Jack.Triangle.global
#check Jack.Triangle.witness
#print axioms Jack.Triangle.witness
#check Jack.reverse_seven
#print axioms Jack.reverse_seven

/- Small.lean -/
#check Jack.Pair.only_two
#print axioms Jack.Pair.only_two
#check Jack.Pair.actions
#print axioms Jack.Pair.actions
#check Jack.Pair.sync
#print axioms Jack.Pair.sync
#check Jack.Pair.fixed
#print axioms Jack.Pair.fixed
#check Jack.Pair.isolated
#print axioms Jack.Pair.isolated
#check Jack.trace_small
#print axioms Jack.trace_small
#check Jack.primary_small
#print axioms Jack.primary_small

/- Sync.lean -/
#check Jack.sync_actions
#print axioms Jack.sync_actions

/- Trace.lean -/
#check Jack.power_comm
#print axioms Jack.power_comm
#check Jack.power_add
#print axioms Jack.power_add
#check Jack.IdemPower.unique
#print axioms Jack.IdemPower.unique
#check Jack.idem_exists
#print axioms Jack.idem_exists
#check Jack.Tr.refl
#print axioms Jack.Tr.refl
#check Jack.Tr.trans
#print axioms Jack.Tr.trans
#check Jack.primary_tr
#print axioms Jack.primary_tr
#check Jack.pstar_tr_all
#print axioms Jack.pstar_tr_all
#check Jack.pstar_tr
#print axioms Jack.pstar_tr
#check Jack.g_pstar
#print axioms Jack.g_pstar
#check Jack.g_tr
#print axioms Jack.g_tr
#check Jack.Subgroup.unitAt
#print axioms Jack.Subgroup.unitAt
#check Jack.Subgroup.idem_eq
#print axioms Jack.Subgroup.idem_eq
#check Jack.tr_group
#print axioms Jack.tr_group

/- TraceDefs.lean -/

/- Check every local declaration, including private proofs and generated code.
Walk the actual expressions without consulting cached axiom summaries. -/
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`Conjugacy).isPrefixOf m then
      for n in d.constNames do
        if (env.toKernelEnv.find? n).isNone then throwError "missing {n}"
        names := names.insert n
  if names.isEmpty then throwError "empty audit"
  let mut pending := names.toArray
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.toKernelEnv.find? n | throwError "missing dependency {n}"
    if let .axiomInfo _ := ci then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "unexpected axiom {n}"
      axs := axs.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  logInfo m!"PASS axiom audit of {names.size} declarations, union {axs.toArray}"
