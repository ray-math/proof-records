import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row370 : Erdos1011Row := ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row372 : Erdos1011Row := ⟨[(67, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row375 : Erdos1011Row := ⟨[(27, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row376 : Erdos1011Row := ⟨[(67, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row380 : Erdos1011Row := ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row382 : Erdos1011Row := ⟨[(27, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row383 : Erdos1011Row := ⟨[(67, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row385 : Erdos1011Row := ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row386 : Erdos1011Row := ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row387 : Erdos1011Row := ⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row389 : Erdos1011Row := ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row391 : Erdos1011Row := ⟨[(7, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk13 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row370,n41SharedS10A6L5StarR127J101T3Kind0Row372,n41SharedS10A6L5StarR127J101T3Kind0Row375,n41SharedS10A6L5StarR127J101T3Kind0Row376,n41SharedS10A6L5StarR127J101T3Kind0Row380,n41SharedS10A6L5StarR127J101T3Kind0Row382,n41SharedS10A6L5StarR127J101T3Kind0Row383,n41SharedS10A6L5StarR127J101T3Kind0Row385,n41SharedS10A6L5StarR127J101T3Kind0Row386,n41SharedS10A6L5StarR127J101T3Kind0Row387,n41SharedS10A6L5StarR127J101T3Kind0Row389,n41SharedS10A6L5StarR127J101T3Kind0Row391]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk13_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [370, 372, 375, 376, 380, 382, 383, 385, 386, 387, 389, 391] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk13, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row370_sub : n41SharedS10A6L5StarR127J101T3Kind0Row370 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row370_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row372_sub : n41SharedS10A6L5StarR127J101T3Kind0Row372 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row372_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row375_sub : n41SharedS10A6L5StarR127J101T3Kind0Row375 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row375_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row376_sub : n41SharedS10A6L5StarR127J101T3Kind0Row376 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row376_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row380_sub : n41SharedS10A6L5StarR127J101T3Kind0Row380 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row380_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row382_sub : n41SharedS10A6L5StarR127J101T3Kind0Row382 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row382_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row383_sub : n41SharedS10A6L5StarR127J101T3Kind0Row383 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row383_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row385_sub : n41SharedS10A6L5StarR127J101T3Kind0Row385 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row385_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row386_sub : n41SharedS10A6L5StarR127J101T3Kind0Row386 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row386_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row387_sub : n41SharedS10A6L5StarR127J101T3Kind0Row387 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row387_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row389_sub : n41SharedS10A6L5StarR127J101T3Kind0Row389 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row389_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row391_sub : n41SharedS10A6L5StarR127J101T3Kind0Row391 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row391_sub
end ProofLab.Erdos1011N41
