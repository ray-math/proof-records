import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row207 : Erdos1011Row := ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row211 : Erdos1011Row := ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row212 : Erdos1011Row := ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row213 : Erdos1011Row := ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row217 : Erdos1011Row := ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row225 : Erdos1011Row := ⟨[(15, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row226 : Erdos1011Row := ⟨[(16, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row233 : Erdos1011Row := ⟨[(2, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row234 : Erdos1011Row := ⟨[(5, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row235 : Erdos1011Row := ⟨[(6, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row236 : Erdos1011Row := ⟨[(25, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row237 : Erdos1011Row := ⟨[(26, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk7 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row207,n41SharedS10A6L5StarR127J101T2Kind0Row211,n41SharedS10A6L5StarR127J101T2Kind0Row212,n41SharedS10A6L5StarR127J101T2Kind0Row213,n41SharedS10A6L5StarR127J101T2Kind0Row217,n41SharedS10A6L5StarR127J101T2Kind0Row225,n41SharedS10A6L5StarR127J101T2Kind0Row226,n41SharedS10A6L5StarR127J101T2Kind0Row233,n41SharedS10A6L5StarR127J101T2Kind0Row234,n41SharedS10A6L5StarR127J101T2Kind0Row235,n41SharedS10A6L5StarR127J101T2Kind0Row236,n41SharedS10A6L5StarR127J101T2Kind0Row237]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk7_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [207, 211, 212, 213, 217, 225, 226, 233, 234, 235, 236, 237] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk7, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row207_sub : n41SharedS10A6L5StarR127J101T2Kind0Row207 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row207_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row211_sub : n41SharedS10A6L5StarR127J101T2Kind0Row211 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row211_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row212_sub : n41SharedS10A6L5StarR127J101T2Kind0Row212 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row212_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row213_sub : n41SharedS10A6L5StarR127J101T2Kind0Row213 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row213_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row217_sub : n41SharedS10A6L5StarR127J101T2Kind0Row217 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row217_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row225_sub : n41SharedS10A6L5StarR127J101T2Kind0Row225 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row225_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row226_sub : n41SharedS10A6L5StarR127J101T2Kind0Row226 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row226_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row233_sub : n41SharedS10A6L5StarR127J101T2Kind0Row233 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row233_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row234_sub : n41SharedS10A6L5StarR127J101T2Kind0Row234 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row234_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row235_sub : n41SharedS10A6L5StarR127J101T2Kind0Row235 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row235_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row236_sub : n41SharedS10A6L5StarR127J101T2Kind0Row236 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row236_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row237_sub : n41SharedS10A6L5StarR127J101T2Kind0Row237 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row237_sub
end ProofLab.Erdos1011N41
