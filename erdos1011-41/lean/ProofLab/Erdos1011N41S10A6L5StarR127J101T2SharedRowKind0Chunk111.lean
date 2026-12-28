import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2321 : Erdos1011Row := ⟨[(37, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2323 : Erdos1011Row := ⟨[(39, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2324 : Erdos1011Row := ⟨[(57, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2325 : Erdos1011Row := ⟨[(58, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2326 : Erdos1011Row := ⟨[(59, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2332 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2336 : Erdos1011Row := ⟨[(35, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2337 : Erdos1011Row := ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2339 : Erdos1011Row := ⟨[(39, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2340 : Erdos1011Row := ⟨[(57, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2341 : Erdos1011Row := ⟨[(58, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2342 : Erdos1011Row := ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk111 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2321,n41SharedS10A6L5StarR127J101T2Kind0Row2323,n41SharedS10A6L5StarR127J101T2Kind0Row2324,n41SharedS10A6L5StarR127J101T2Kind0Row2325,n41SharedS10A6L5StarR127J101T2Kind0Row2326,n41SharedS10A6L5StarR127J101T2Kind0Row2332,n41SharedS10A6L5StarR127J101T2Kind0Row2336,n41SharedS10A6L5StarR127J101T2Kind0Row2337,n41SharedS10A6L5StarR127J101T2Kind0Row2339,n41SharedS10A6L5StarR127J101T2Kind0Row2340,n41SharedS10A6L5StarR127J101T2Kind0Row2341,n41SharedS10A6L5StarR127J101T2Kind0Row2342]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk111_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk111 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2321, 2323, 2324, 2325, 2326, 2332, 2336, 2337, 2339, 2340, 2341, 2342] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk111, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk111_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2321_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2321 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2321_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2323_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2323 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2323_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2324_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2324 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2324_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2325_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2325 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2325_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2326_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2326 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2326_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2332_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2332 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2332_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2336_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2336 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2336_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2337_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2337 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2337_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2339_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2339 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2339_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2340_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2340 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2340_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2341_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2341 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2341_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2342_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2342 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2342_sub
end ProofLab.Erdos1011N41
