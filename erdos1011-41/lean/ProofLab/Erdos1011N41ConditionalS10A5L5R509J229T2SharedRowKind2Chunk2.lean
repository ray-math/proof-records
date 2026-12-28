import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind2Row64 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row65 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row66 : Erdos1011Row := ⟨[(1684, (1 : Int)), (660, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row67 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row68 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row71 : Erdos1011Row := ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row73 : Erdos1011Row := ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row75 : Erdos1011Row := ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row76 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row77 : Erdos1011Row := ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row78 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row79 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind2Row64,n41SharedConditionalS10A5L5R509J229T2Kind2Row65,n41SharedConditionalS10A5L5R509J229T2Kind2Row66,n41SharedConditionalS10A5L5R509J229T2Kind2Row67,n41SharedConditionalS10A5L5R509J229T2Kind2Row68,n41SharedConditionalS10A5L5R509J229T2Kind2Row71,n41SharedConditionalS10A5L5R509J229T2Kind2Row73,n41SharedConditionalS10A5L5R509J229T2Kind2Row75,n41SharedConditionalS10A5L5R509J229T2Kind2Row76,n41SharedConditionalS10A5L5R509J229T2Kind2Row77,n41SharedConditionalS10A5L5R509J229T2Kind2Row78,n41SharedConditionalS10A5L5R509J229T2Kind2Row79]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_eq : n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 509)) [64, 65, 66, 67, 68, 71, 73, 75, 76, 77, 78, 79] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row64_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row64 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row64_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row65_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row65 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row65_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row66_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row66 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row66_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row67_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row67 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row67_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row68_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row68 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row68_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row71_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row71 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row71_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row73_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row73 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row73_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row75_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row75 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row75_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row76_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row76 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row76_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row77_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row77 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row77_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row78_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row78 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row78_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row79_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row79 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row79_sub
end ProofLab.Erdos1011N41
