import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row360 : Erdos1011Row := ⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row361 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row371 : Erdos1011Row := ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row377 : Erdos1011Row := ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row380 : Erdos1011Row := ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row390 : Erdos1011Row := ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row392 : Erdos1011Row := ⟨[(27, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row393 : Erdos1011Row := ⟨[(67, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row395 : Erdos1011Row := ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row399 : Erdos1011Row := ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row401 : Erdos1011Row := ⟨[(7, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row402 : Erdos1011Row := ⟨[(36, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk6 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row360,n41SharedS10A5L5R127J101T5Kind0Row361,n41SharedS10A5L5R127J101T5Kind0Row371,n41SharedS10A5L5R127J101T5Kind0Row377,n41SharedS10A5L5R127J101T5Kind0Row380,n41SharedS10A5L5R127J101T5Kind0Row390,n41SharedS10A5L5R127J101T5Kind0Row392,n41SharedS10A5L5R127J101T5Kind0Row393,n41SharedS10A5L5R127J101T5Kind0Row395,n41SharedS10A5L5R127J101T5Kind0Row399,n41SharedS10A5L5R127J101T5Kind0Row401,n41SharedS10A5L5R127J101T5Kind0Row402]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk6_eq : n41SharedS10A5L5R127J101T5Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [360, 361, 371, 377, 380, 390, 392, 393, 395, 399, 401, 402] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk6_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk6, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row360_sub : n41SharedS10A5L5R127J101T5Kind0Row360 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row360_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row361_sub : n41SharedS10A5L5R127J101T5Kind0Row361 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row361_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row371_sub : n41SharedS10A5L5R127J101T5Kind0Row371 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row371_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row377_sub : n41SharedS10A5L5R127J101T5Kind0Row377 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row377_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row380_sub : n41SharedS10A5L5R127J101T5Kind0Row380 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row380_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row390_sub : n41SharedS10A5L5R127J101T5Kind0Row390 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row390_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row392_sub : n41SharedS10A5L5R127J101T5Kind0Row392 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row392_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row393_sub : n41SharedS10A5L5R127J101T5Kind0Row393 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row393_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row395_sub : n41SharedS10A5L5R127J101T5Kind0Row395 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row395_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row399_sub : n41SharedS10A5L5R127J101T5Kind0Row399 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row399_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row401_sub : n41SharedS10A5L5R127J101T5Kind0Row401 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row401_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row402_sub : n41SharedS10A5L5R127J101T5Kind0Row402 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row402_sub
end ProofLab.Erdos1011N41
