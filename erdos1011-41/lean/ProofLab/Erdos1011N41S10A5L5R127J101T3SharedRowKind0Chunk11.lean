import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row295 : Erdos1011Row := ⟨[(27, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row299 : Erdos1011Row := ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row300 : Erdos1011Row := ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row301 : Erdos1011Row := ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row309 : Erdos1011Row := ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row314 : Erdos1011Row := ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row315 : Erdos1011Row := ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row320 : Erdos1011Row := ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row321 : Erdos1011Row := ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row323 : Erdos1011Row := ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row324 : Erdos1011Row := ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row325 : Erdos1011Row := ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk11 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row295,n41SharedS10A5L5R127J101T3Kind0Row299,n41SharedS10A5L5R127J101T3Kind0Row300,n41SharedS10A5L5R127J101T3Kind0Row301,n41SharedS10A5L5R127J101T3Kind0Row309,n41SharedS10A5L5R127J101T3Kind0Row314,n41SharedS10A5L5R127J101T3Kind0Row315,n41SharedS10A5L5R127J101T3Kind0Row320,n41SharedS10A5L5R127J101T3Kind0Row321,n41SharedS10A5L5R127J101T3Kind0Row323,n41SharedS10A5L5R127J101T3Kind0Row324,n41SharedS10A5L5R127J101T3Kind0Row325]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk11_eq : n41SharedS10A5L5R127J101T3Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [295, 299, 300, 301, 309, 314, 315, 320, 321, 323, 324, 325] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk11_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk11, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row295_sub : n41SharedS10A5L5R127J101T3Kind0Row295 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row295_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row299_sub : n41SharedS10A5L5R127J101T3Kind0Row299 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row299_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row300_sub : n41SharedS10A5L5R127J101T3Kind0Row300 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row300_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row301_sub : n41SharedS10A5L5R127J101T3Kind0Row301 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row301_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row309_sub : n41SharedS10A5L5R127J101T3Kind0Row309 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row309_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row314_sub : n41SharedS10A5L5R127J101T3Kind0Row314 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row314_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row315_sub : n41SharedS10A5L5R127J101T3Kind0Row315 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row315_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row320_sub : n41SharedS10A5L5R127J101T3Kind0Row320 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row320_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row321_sub : n41SharedS10A5L5R127J101T3Kind0Row321 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row321_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row323_sub : n41SharedS10A5L5R127J101T3Kind0Row323 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row323_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row324_sub : n41SharedS10A5L5R127J101T3Kind0Row324 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row324_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row325_sub : n41SharedS10A5L5R127J101T3Kind0Row325 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row325_sub
end ProofLab.Erdos1011N41
