import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind2Row140 : Erdos1011Row := ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row143 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row144 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row145 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row146 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row147 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row148 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row149 : Erdos1011Row := ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row150 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row151 : Erdos1011Row := ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row154 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind2Row155 : Erdos1011Row := ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind2Row140,n41SharedConditionalS10A5L5R509J229T2Kind2Row143,n41SharedConditionalS10A5L5R509J229T2Kind2Row144,n41SharedConditionalS10A5L5R509J229T2Kind2Row145,n41SharedConditionalS10A5L5R509J229T2Kind2Row146,n41SharedConditionalS10A5L5R509J229T2Kind2Row147,n41SharedConditionalS10A5L5R509J229T2Kind2Row148,n41SharedConditionalS10A5L5R509J229T2Kind2Row149,n41SharedConditionalS10A5L5R509J229T2Kind2Row150,n41SharedConditionalS10A5L5R509J229T2Kind2Row151,n41SharedConditionalS10A5L5R509J229T2Kind2Row154,n41SharedConditionalS10A5L5R509J229T2Kind2Row155]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_eq : n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 509)) [140, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row140_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row140 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row140_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row143_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row143 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row143_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row144_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row144 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row144_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row145_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row145 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row145_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row146_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row146 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row146_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row147_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row147 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row147_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row148_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row148 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row148_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row149_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row149 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row149_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row150_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row150 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row150_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row151_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row151 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row151_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row154_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row154 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row154_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind2Row155_sub : n41SharedConditionalS10A5L5R509J229T2Kind2Row155 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind2Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind2Row155_sub
end ProofLab.Erdos1011N41
