import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row198 : Erdos1011Row := ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row199 : Erdos1011Row := ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row200 : Erdos1011Row := ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row201 : Erdos1011Row := ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row202 : Erdos1011Row := ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row204 : Erdos1011Row := ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row205 : Erdos1011Row := ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row206 : Erdos1011Row := ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row207 : Erdos1011Row := ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row208 : Erdos1011Row := ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row209 : Erdos1011Row := ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row210 : Erdos1011Row := ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row198,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row199,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row200,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row201,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row202,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row204,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row205,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row206,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row207,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row208,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row209,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row210]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [198, 199, 200, 201, 202, 204, 205, 206, 207, 208, 209, 210] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row198_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row198 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row198_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row199_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row199 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row199_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row200_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row200 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row200_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row201_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row201 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row201_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row202_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row202 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row202_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row204_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row204 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row204_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row205_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row205 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row205_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row206_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row206 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row206_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row207_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row207 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row207_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row208_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row208 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row208_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row209_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row209 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row209_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row210_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row210 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row210_sub
end ProofLab.Erdos1011N41
