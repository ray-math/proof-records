import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row121 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row124 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row127 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row128 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row129 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row130 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row131 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row132 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row138 : Erdos1011Row := ⟨[(1772, (1 : Int)), (748, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row139 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row140 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row141 : Erdos1011Row := ⟨[(1780, (1 : Int)), (756, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row121,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row124,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row127,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row128,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row129,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row130,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row131,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row132,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row138,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row139,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row140,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row141]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [121, 124, 127, 128, 129, 130, 131, 132, 138, 139, 140, 141] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row121_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row121 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row121_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row124_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row124 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row124_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row127_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row127 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row127_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row128_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row128 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row128_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row129_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row129 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row129_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row130_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row130 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row130_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row131_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row131 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row131_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row132_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row132 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row132_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row138_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row138 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row138_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row139_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row139 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row139_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row140_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row140 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row140_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row141_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row141 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row141_sub
end ProofLab.Erdos1011N41
