import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1390 : Erdos1011Row := ⟨[(27, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1391 : Erdos1011Row := ⟨[(29, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1392 : Erdos1011Row := ⟨[(79, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1396 : Erdos1011Row := ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1397 : Erdos1011Row := ⟨[(27, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1398 : Erdos1011Row := ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1400 : Erdos1011Row := ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1401 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1402 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1403 : Erdos1011Row := ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1405 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1406 : Erdos1011Row := ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk39 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1390,n41SharedS10A6L5StarR127J101T4Kind0Row1391,n41SharedS10A6L5StarR127J101T4Kind0Row1392,n41SharedS10A6L5StarR127J101T4Kind0Row1396,n41SharedS10A6L5StarR127J101T4Kind0Row1397,n41SharedS10A6L5StarR127J101T4Kind0Row1398,n41SharedS10A6L5StarR127J101T4Kind0Row1400,n41SharedS10A6L5StarR127J101T4Kind0Row1401,n41SharedS10A6L5StarR127J101T4Kind0Row1402,n41SharedS10A6L5StarR127J101T4Kind0Row1403,n41SharedS10A6L5StarR127J101T4Kind0Row1405,n41SharedS10A6L5StarR127J101T4Kind0Row1406]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk39_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk39 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1390, 1391, 1392, 1396, 1397, 1398, 1400, 1401, 1402, 1403, 1405, 1406] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk39, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk39_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1390_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1390 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1390_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1391_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1391 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1391_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1392_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1392 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1392_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1396_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1396 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1396_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1397_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1397 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1397_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1398_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1398 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1398_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1400_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1400 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1400_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1401_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1401 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1401_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1402_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1402 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1402_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1403_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1403 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1403_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1405_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1405 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1405_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1406_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1406 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1406_sub
end ProofLab.Erdos1011N41
