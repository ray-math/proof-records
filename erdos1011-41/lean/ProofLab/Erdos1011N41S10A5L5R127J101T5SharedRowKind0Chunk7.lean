import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row407 : Erdos1011Row := ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row409 : Erdos1011Row := ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row414 : Erdos1011Row := ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row417 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row418 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row428 : Erdos1011Row := ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row437 : Erdos1011Row := ⟨[(7, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row439 : Erdos1011Row := ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row440 : Erdos1011Row := ⟨[(67, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row442 : Erdos1011Row := ⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row443 : Erdos1011Row := ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row451 : Erdos1011Row := ⟨[(27, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk7 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row407,n41SharedS10A5L5R127J101T5Kind0Row409,n41SharedS10A5L5R127J101T5Kind0Row414,n41SharedS10A5L5R127J101T5Kind0Row417,n41SharedS10A5L5R127J101T5Kind0Row418,n41SharedS10A5L5R127J101T5Kind0Row428,n41SharedS10A5L5R127J101T5Kind0Row437,n41SharedS10A5L5R127J101T5Kind0Row439,n41SharedS10A5L5R127J101T5Kind0Row440,n41SharedS10A5L5R127J101T5Kind0Row442,n41SharedS10A5L5R127J101T5Kind0Row443,n41SharedS10A5L5R127J101T5Kind0Row451]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk7_eq : n41SharedS10A5L5R127J101T5Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [407, 409, 414, 417, 418, 428, 437, 439, 440, 442, 443, 451] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk7_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk7, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row407_sub : n41SharedS10A5L5R127J101T5Kind0Row407 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row407_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row409_sub : n41SharedS10A5L5R127J101T5Kind0Row409 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row409_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row414_sub : n41SharedS10A5L5R127J101T5Kind0Row414 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row414_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row417_sub : n41SharedS10A5L5R127J101T5Kind0Row417 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row417_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row418_sub : n41SharedS10A5L5R127J101T5Kind0Row418 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row418_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row428_sub : n41SharedS10A5L5R127J101T5Kind0Row428 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row428_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row437_sub : n41SharedS10A5L5R127J101T5Kind0Row437 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row437_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row439_sub : n41SharedS10A5L5R127J101T5Kind0Row439 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row439_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row440_sub : n41SharedS10A5L5R127J101T5Kind0Row440 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row440_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row442_sub : n41SharedS10A5L5R127J101T5Kind0Row442 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row442_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row443_sub : n41SharedS10A5L5R127J101T5Kind0Row443 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row443_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row451_sub : n41SharedS10A5L5R127J101T5Kind0Row451 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row451_sub
end ProofLab.Erdos1011N41
