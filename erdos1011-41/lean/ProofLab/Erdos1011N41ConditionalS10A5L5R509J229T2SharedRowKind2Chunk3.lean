import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind2Row82 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row84 : Erdos1011Row := ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row86 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row87 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row88 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row89 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row90 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row92 : Erdos1011Row := ⟨[(1765, (1 : Int)), (741, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row93 : Erdos1011Row := ⟨[(1766, (1 : Int)), (742, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row95 : Erdos1011Row := ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row97 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row98 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind2Row82,n41SharedConditionalS10A5L5R509J229T2Kind2Row84,n41SharedConditionalS10A5L5R509J229T2Kind2Row86,n41SharedConditionalS10A5L5R509J229T2Kind2Row87,n41SharedConditionalS10A5L5R509J229T2Kind2Row88,n41SharedConditionalS10A5L5R509J229T2Kind2Row89,n41SharedConditionalS10A5L5R509J229T2Kind2Row90,n41SharedConditionalS10A5L5R509J229T2Kind2Row92,n41SharedConditionalS10A5L5R509J229T2Kind2Row93,n41SharedConditionalS10A5L5R509J229T2Kind2Row95,n41SharedConditionalS10A5L5R509J229T2Kind2Row97,n41SharedConditionalS10A5L5R509J229T2Kind2Row98]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_eq : n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 509)) [82, 84, 86, 87, 88, 89, 90, 92, 93, 95, 97, 98] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row82_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row82 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row82_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row84_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row84 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row84_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row86_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row86 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row86_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row87_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row87 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row87_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row88_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row88 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row88_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row89_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row89 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row89_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row90_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row90 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row90_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row92_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row92 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row92_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row93_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row93 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row93_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row95_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row95 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row95_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row97_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row97 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row97_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row98_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row98 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row98_sub
end ProofLab.Erdos1011N41
