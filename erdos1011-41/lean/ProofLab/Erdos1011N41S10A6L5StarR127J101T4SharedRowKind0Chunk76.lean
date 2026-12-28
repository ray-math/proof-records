import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row2408 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2414 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2420 : Erdos1011Row := ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2421 : Erdos1011Row := ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2422 : Erdos1011Row := ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2423 : Erdos1011Row := ⟨[(67, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2424 : Erdos1011Row := ⟨[(68, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2425 : Erdos1011Row := ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2432 : Erdos1011Row := ⟨[(7, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2433 : Erdos1011Row := ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2434 : Erdos1011Row := ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2436 : Erdos1011Row := ⟨[(27, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk76 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row2408,n41SharedS10A6L5StarR127J101T4Kind0Row2414,n41SharedS10A6L5StarR127J101T4Kind0Row2420,n41SharedS10A6L5StarR127J101T4Kind0Row2421,n41SharedS10A6L5StarR127J101T4Kind0Row2422,n41SharedS10A6L5StarR127J101T4Kind0Row2423,n41SharedS10A6L5StarR127J101T4Kind0Row2424,n41SharedS10A6L5StarR127J101T4Kind0Row2425,n41SharedS10A6L5StarR127J101T4Kind0Row2432,n41SharedS10A6L5StarR127J101T4Kind0Row2433,n41SharedS10A6L5StarR127J101T4Kind0Row2434,n41SharedS10A6L5StarR127J101T4Kind0Row2436]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk76_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk76 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [2408, 2414, 2420, 2421, 2422, 2423, 2424, 2425, 2432, 2433, 2434, 2436] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk76, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk76_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2408_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2408 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2408_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2414_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2414 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2414_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2420_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2420 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2420_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2421_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2421 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2421_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2422_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2422 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2422_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2423_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2423 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2423_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2424_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2424 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2424_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2425_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2425 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2425_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2432_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2432 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2432_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2433_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2433 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2433_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2434_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2434 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2434_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2436_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2436 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2436_sub
end ProofLab.Erdos1011N41
