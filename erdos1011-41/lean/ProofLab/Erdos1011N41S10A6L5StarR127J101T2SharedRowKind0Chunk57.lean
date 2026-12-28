import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1355 : Erdos1011Row := ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1356 : Erdos1011Row := ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1358 : Erdos1011Row := ⟨[(14, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1359 : Erdos1011Row := ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1360 : Erdos1011Row := ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1362 : Erdos1011Row := ⟨[(45, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1363 : Erdos1011Row := ⟨[(46, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1364 : Erdos1011Row := ⟨[(49, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1366 : Erdos1011Row := ⟨[(59, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1367 : Erdos1011Row := ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1372 : Erdos1011Row := ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1373 : Erdos1011Row := ⟨[(45, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk57 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1355,n41SharedS10A6L5StarR127J101T2Kind0Row1356,n41SharedS10A6L5StarR127J101T2Kind0Row1358,n41SharedS10A6L5StarR127J101T2Kind0Row1359,n41SharedS10A6L5StarR127J101T2Kind0Row1360,n41SharedS10A6L5StarR127J101T2Kind0Row1362,n41SharedS10A6L5StarR127J101T2Kind0Row1363,n41SharedS10A6L5StarR127J101T2Kind0Row1364,n41SharedS10A6L5StarR127J101T2Kind0Row1366,n41SharedS10A6L5StarR127J101T2Kind0Row1367,n41SharedS10A6L5StarR127J101T2Kind0Row1372,n41SharedS10A6L5StarR127J101T2Kind0Row1373]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk57_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1355, 1356, 1358, 1359, 1360, 1362, 1363, 1364, 1366, 1367, 1372, 1373] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk57, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk57_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1355_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1355 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1355_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1356_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1356 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1356_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1358_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1358 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1358_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1359_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1359 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1359_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1360_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1360 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1360_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1362_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1362 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1362_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1363_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1363 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1363_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1364_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1364 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1364_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1366_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1366 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1366_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1367_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1367 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1367_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1372_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1372 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1372_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1373_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1373 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1373_sub
end ProofLab.Erdos1011N41
