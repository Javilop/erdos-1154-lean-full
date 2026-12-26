import E1154.CTM.IterandTree
import E1154.CTM.IterandNorm
import E1154.CTM.IterandPoset
import E1154.CTM.IterandProper
import E1154.CTM.IterandSpec
import E1154.CTM.IterandReflect
import E1154.CTM.IterandSlalom
import E1154.CTM.IterandFront
import E1154.CTM.IterandTreeIter
import E1154.CTM.IterandCoord
import E1154.CTM.FinTree.Schedule
import E1154.CTM.IterandFinTree
import E1154.CTM.FinTree.LocalNarrowFin
import E1154.CTM.FinTree.LocalSuccessor
import E1154.CTM.FinTree.LocalBranches
import E1154.CTM.FinTree.LocalFinite
import E1154.CTM.FinTree.Slalom
import E1154.CTM.IterandLocalize
import E1154.CTM.TailRound
import E1154.CTM.TailDefinable
import E1154.CTM.SepName
import E1154.CTM.TailActivate
import E1154.CTM.TailLocalize
import E1154.CTM.TailRoundExists

-- WP2: the main results so far use only the standard axioms.
#print axioms E1154.CTM.Iterand.CappedNorm.LeN.trans
#print axioms E1154.CTM.Iterand.CappedNorm.fusion
#print axioms E1154.CTM.Iterand.CappedNorm.exists_front
#print axioms E1154.CTM.Iterand.CappedNorm.exists_finite_compat
#print axioms E1154.CTM.Iterand.CappedNorm.isCond_full
#print axioms E1154.CTM.Iterand.CappedNorm.IsCond.exists_branching
#print axioms E1154.CTM.Iterand.paperNorm
#print axioms E1154.CTM.Iterand.capNor_split
#print axioms E1154.CTM.Iterand.iterPoset
#print axioms E1154.CTM.Iterand.iterDescribed
#print axioms E1154.CTM.Iterand.iterPoset_le_st
#print axioms E1154.CTM.Iterand.iterPoset_isAxiomA
#print axioms E1154.CTM.Iterand.iterPoset_isProper
#print axioms E1154.CTM.Iterand.iterPoset_isPic
#print axioms E1154.CTM.Iterand.iterPoset_addsReal
#print axioms E1154.CTM.Iterand.iterSpec_allPic
#print axioms E1154.CTM.Iterand.iterSpec_aleph2CC
#print axioms E1154.CTM.Iterand.iterSpec_alephNatIn_eq
#print axioms E1154.CTM.Iterand.iterSpec_continuumEqAleph2In
#print axioms ForcingToolkit.CTM.StageReflect.reflect
#print axioms ForcingToolkit.CTM.StageReflect.trace_early_def
#print axioms E1154.CTM.Iterand.reflect_stage
#print axioms E1154.CTM.Iterand.iterSpec_reflect_stage
#print axioms E1154.CTM.Iterand.genSlalom_isSlalom
#print axioms E1154.CTM.Iterand.genSlalom_slalomIn
#print axioms E1154.CTM.Iterand.iterSpec_exists_slalom
#print axioms E1154.CTM.Iterand.exists_front_in
#print axioms E1154.CTM.Iterand.exists_reading
#print axioms E1154.CTM.Iterand.iterLeAt_fusion
#print axioms E1154.CTM.Iterand.iterSpec_eval
#print axioms E1154.CTM.Iterand.iterSpec_allProper
#print axioms E1154.CTM.Iterand.exists_step_coord
#print axioms E1154.CTM.Iterand.iterSpec_exists_coord
#print axioms E1154.CTM.Iterand.iterLeAt_narrowFin
#print axioms TopologyByExample.Forcing.FinTree.treeIterFusion
#print axioms TopologyByExample.Forcing.FinTree.treeIter_fusion_meet
#print axioms TopologyByExample.Forcing.FinTree.treeIter_schedule
#print axioms TopologyByExample.Forcing.FinTree.treeIter_schedule_generic
#print axioms TopologyByExample.Forcing.FinTree.TreeIterLocal.uniform_formula
#print axioms E1154.CTM.Iterand.iTest_iff
#print axioms E1154.CTM.Iterand.iterFinTree
#print axioms TopologyByExample.Forcing.FinTree.TreeIterLocal.narrowFin_fibre
#print axioms TopologyByExample.Forcing.FinTree.TreeIterLocal.keep_formula
#print axioms TopologyByExample.Forcing.FinTree.TreeIterLocal.narrowFin_successor
#print axioms TopologyByExample.Forcing.FinTree.treeIter_mix
#print axioms TopologyByExample.Forcing.FinTree.TreeIterLocal.mix_branches
#print axioms TopologyByExample.Forcing.FinTree.TreeIterLocal.narrowFin_successor_fin
#print axioms TopologyByExample.Forcing.FinTree.TreeIterLocal.treeIter_keep_predense_finite
#print axioms TopologyByExample.Forcing.FinTree.treeIter_slalom
#print axioms E1154.CTM.Iterand.iter_keep_predense_finite
#print axioms E1154.CTM.Iterand.iter_slalom
#print axioms E1154.CTM.Iterand.stemNormOn_st
#print axioms E1154.CTM.Iterand.uniform_pure
#print axioms E1154.CTM.Iterand.throughSet_mem
#print axioms E1154.CTM.Iterand.definable_bitsRead
#print axioms E1154.CTM.Iterand.definable_treeRead
#print axioms E1154.CTM.Iterand.definable_activated
#print axioms E1154.CTM.exists_sepName
#print axioms E1154.CTM.exists_sepName_omega
#print axioms E1154.CTM.Iterand.coneOn_st
#print axioms E1154.CTM.Iterand.stemNormOn_cone
#print axioms E1154.CTM.Iterand.exists_activate
#print axioms E1154.CTM.Iterand.exists_forces_pure
#print axioms E1154.CTM.Iterand.exists_cone_front
#print axioms E1154.CTM.Iterand.throughC_restrict
#print axioms E1154.CTM.Iterand.throughC_mono
#print axioms E1154.CTM.Iterand.covD_st
#print axioms E1154.CTM.Iterand.cmpAllD_st
#print axioms E1154.CTM.Iterand.cone_successor
#print axioms E1154.CTM.Iterand.mem_finZ
#print axioms E1154.CTM.Iterand.definable_ctab
#print axioms E1154.CTM.Iterand.thAll_iff
#print axioms E1154.CTM.Iterand.ctab_generic
#print axioms E1154.CTM.Iterand.iter_keep_ctab
#print axioms E1154.CTM.Iterand.keep_mono
#print axioms E1154.CTM.Iterand.activated_of_keep
#print axioms E1154.CTM.Iterand.readsBy_of_ctab
#print axioms E1154.CTM.Iterand.exists_bits_step
#print axioms E1154.CTM.Iterand.exists_tree_step
#print axioms E1154.CTM.Iterand.exists_round
#print axioms E1154.CTM.Iterand.exists_round_inj
