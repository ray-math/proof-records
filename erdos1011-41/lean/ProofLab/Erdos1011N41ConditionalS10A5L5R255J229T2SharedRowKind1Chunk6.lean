import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind1Row137 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row138 : Erdos1011Row := ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row140 : Erdos1011Row := ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row141 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row143 : Erdos1011Row := ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row144 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row145 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row146 : Erdos1011Row := ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row147 : Erdos1011Row := ⟨[(1812, (1 : Int)), (788, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row148 : Erdos1011Row := ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row149 : Erdos1011Row := ⟨[(1816, (1 : Int)), (792, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row150 : Erdos1011Row := ⟨[(1828, (1 : Int)), (804, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind1Row137,n41SharedConditionalS10A5L5R255J229T2Kind1Row138,n41SharedConditionalS10A5L5R255J229T2Kind1Row140,n41SharedConditionalS10A5L5R255J229T2Kind1Row141,n41SharedConditionalS10A5L5R255J229T2Kind1Row143,n41SharedConditionalS10A5L5R255J229T2Kind1Row144,n41SharedConditionalS10A5L5R255J229T2Kind1Row145,n41SharedConditionalS10A5L5R255J229T2Kind1Row146,n41SharedConditionalS10A5L5R255J229T2Kind1Row147,n41SharedConditionalS10A5L5R255J229T2Kind1Row148,n41SharedConditionalS10A5L5R255J229T2Kind1Row149,n41SharedConditionalS10A5L5R255J229T2Kind1Row150]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_eq : n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 255)) [137, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row137_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row137 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row137_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row138_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row138 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row138_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row140_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row140 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row140_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row141_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row141 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row141_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row143_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row143 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row143_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row144_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row144 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row144_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row145_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row145 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row145_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row146_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row146 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row146_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row147_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row147 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row147_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row148_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row148 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row148_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row149_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row149 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row149_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row150_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row150 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row150_sub
end ProofLab.Erdos1011N41
