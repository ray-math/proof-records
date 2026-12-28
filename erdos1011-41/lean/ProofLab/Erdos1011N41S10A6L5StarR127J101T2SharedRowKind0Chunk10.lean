import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row299 : Erdos1011Row := ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row301 : Erdos1011Row := ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row304 : Erdos1011Row := ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row305 : Erdos1011Row := ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row310 : Erdos1011Row := ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row311 : Erdos1011Row := ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row313 : Erdos1011Row := ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row315 : Erdos1011Row := ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row319 : Erdos1011Row := ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row323 : Erdos1011Row := ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row325 : Erdos1011Row := ⟨[(27, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row326 : Erdos1011Row := ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk10 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row299,n41SharedS10A6L5StarR127J101T2Kind0Row301,n41SharedS10A6L5StarR127J101T2Kind0Row304,n41SharedS10A6L5StarR127J101T2Kind0Row305,n41SharedS10A6L5StarR127J101T2Kind0Row310,n41SharedS10A6L5StarR127J101T2Kind0Row311,n41SharedS10A6L5StarR127J101T2Kind0Row313,n41SharedS10A6L5StarR127J101T2Kind0Row315,n41SharedS10A6L5StarR127J101T2Kind0Row319,n41SharedS10A6L5StarR127J101T2Kind0Row323,n41SharedS10A6L5StarR127J101T2Kind0Row325,n41SharedS10A6L5StarR127J101T2Kind0Row326]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk10_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [299, 301, 304, 305, 310, 311, 313, 315, 319, 323, 325, 326] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk10, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row299_sub : n41SharedS10A6L5StarR127J101T2Kind0Row299 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row299_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row301_sub : n41SharedS10A6L5StarR127J101T2Kind0Row301 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row301_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row304_sub : n41SharedS10A6L5StarR127J101T2Kind0Row304 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row304_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row305_sub : n41SharedS10A6L5StarR127J101T2Kind0Row305 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row305_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row310_sub : n41SharedS10A6L5StarR127J101T2Kind0Row310 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row310_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row311_sub : n41SharedS10A6L5StarR127J101T2Kind0Row311 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row311_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row313_sub : n41SharedS10A6L5StarR127J101T2Kind0Row313 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row313_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row315_sub : n41SharedS10A6L5StarR127J101T2Kind0Row315 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row315_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row319_sub : n41SharedS10A6L5StarR127J101T2Kind0Row319 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row319_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row323_sub : n41SharedS10A6L5StarR127J101T2Kind0Row323 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row323_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row325_sub : n41SharedS10A6L5StarR127J101T2Kind0Row325 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row325_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row326_sub : n41SharedS10A6L5StarR127J101T2Kind0Row326 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row326_sub
end ProofLab.Erdos1011N41
