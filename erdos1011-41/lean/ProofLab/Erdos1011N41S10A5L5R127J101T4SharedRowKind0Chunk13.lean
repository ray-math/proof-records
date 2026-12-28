import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row402 : Erdos1011Row := ⟨[(36, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row403 : Erdos1011Row := ⟨[(37, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row404 : Erdos1011Row := ⟨[(67, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row407 : Erdos1011Row := ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row408 : Erdos1011Row := ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row409 : Erdos1011Row := ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row410 : Erdos1011Row := ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row411 : Erdos1011Row := ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row413 : Erdos1011Row := ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row414 : Erdos1011Row := ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row415 : Erdos1011Row := ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row417 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk13 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row402,n41SharedS10A5L5R127J101T4Kind0Row403,n41SharedS10A5L5R127J101T4Kind0Row404,n41SharedS10A5L5R127J101T4Kind0Row407,n41SharedS10A5L5R127J101T4Kind0Row408,n41SharedS10A5L5R127J101T4Kind0Row409,n41SharedS10A5L5R127J101T4Kind0Row410,n41SharedS10A5L5R127J101T4Kind0Row411,n41SharedS10A5L5R127J101T4Kind0Row413,n41SharedS10A5L5R127J101T4Kind0Row414,n41SharedS10A5L5R127J101T4Kind0Row415,n41SharedS10A5L5R127J101T4Kind0Row417]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk13_eq : n41SharedS10A5L5R127J101T4Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [402, 403, 404, 407, 408, 409, 410, 411, 413, 414, 415, 417] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk13_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk13, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row402_sub : n41SharedS10A5L5R127J101T4Kind0Row402 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row402_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row403_sub : n41SharedS10A5L5R127J101T4Kind0Row403 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row403_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row404_sub : n41SharedS10A5L5R127J101T4Kind0Row404 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row404_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row407_sub : n41SharedS10A5L5R127J101T4Kind0Row407 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row407_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row408_sub : n41SharedS10A5L5R127J101T4Kind0Row408 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row408_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row409_sub : n41SharedS10A5L5R127J101T4Kind0Row409 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row409_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row410_sub : n41SharedS10A5L5R127J101T4Kind0Row410 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row410_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row411_sub : n41SharedS10A5L5R127J101T4Kind0Row411 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row411_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row413_sub : n41SharedS10A5L5R127J101T4Kind0Row413 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row413_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row414_sub : n41SharedS10A5L5R127J101T4Kind0Row414 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row414_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row415_sub : n41SharedS10A5L5R127J101T4Kind0Row415 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row415_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row417_sub : n41SharedS10A5L5R127J101T4Kind0Row417 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row417_sub
end ProofLab.Erdos1011N41
