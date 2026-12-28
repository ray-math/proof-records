import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row392 : Erdos1011Row := ⟨[(36, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row394 : Erdos1011Row := ⟨[(67, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row397 : Erdos1011Row := ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row399 : Erdos1011Row := ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row400 : Erdos1011Row := ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row401 : Erdos1011Row := ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row403 : Erdos1011Row := ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row404 : Erdos1011Row := ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row405 : Erdos1011Row := ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row407 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row408 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row410 : Erdos1011Row := ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk14 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row392,n41SharedS10A6L5StarR127J101T3Kind0Row394,n41SharedS10A6L5StarR127J101T3Kind0Row397,n41SharedS10A6L5StarR127J101T3Kind0Row399,n41SharedS10A6L5StarR127J101T3Kind0Row400,n41SharedS10A6L5StarR127J101T3Kind0Row401,n41SharedS10A6L5StarR127J101T3Kind0Row403,n41SharedS10A6L5StarR127J101T3Kind0Row404,n41SharedS10A6L5StarR127J101T3Kind0Row405,n41SharedS10A6L5StarR127J101T3Kind0Row407,n41SharedS10A6L5StarR127J101T3Kind0Row408,n41SharedS10A6L5StarR127J101T3Kind0Row410]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk14_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk14 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [392, 394, 397, 399, 400, 401, 403, 404, 405, 407, 408, 410] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk14, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row392_sub : n41SharedS10A6L5StarR127J101T3Kind0Row392 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row392_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row394_sub : n41SharedS10A6L5StarR127J101T3Kind0Row394 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row394_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row397_sub : n41SharedS10A6L5StarR127J101T3Kind0Row397 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row397_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row399_sub : n41SharedS10A6L5StarR127J101T3Kind0Row399 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row399_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row400_sub : n41SharedS10A6L5StarR127J101T3Kind0Row400 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row400_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row401_sub : n41SharedS10A6L5StarR127J101T3Kind0Row401 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row401_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row403_sub : n41SharedS10A6L5StarR127J101T3Kind0Row403 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row403_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row404_sub : n41SharedS10A6L5StarR127J101T3Kind0Row404 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row404_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row405_sub : n41SharedS10A6L5StarR127J101T3Kind0Row405 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row405_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row407_sub : n41SharedS10A6L5StarR127J101T3Kind0Row407 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row407_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row408_sub : n41SharedS10A6L5StarR127J101T3Kind0Row408 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row408_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row410_sub : n41SharedS10A6L5StarR127J101T3Kind0Row410 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row410_sub
end ProofLab.Erdos1011N41
