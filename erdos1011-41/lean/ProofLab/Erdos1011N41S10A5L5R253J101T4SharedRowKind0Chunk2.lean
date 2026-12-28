import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row65 : Erdos1011Row := ⟨[(25, (1 : Int)), (35, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row66 : Erdos1011Row := ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row67 : Erdos1011Row := ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row72 : Erdos1011Row := ⟨[(24, (1 : Int)), (27, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row76 : Erdos1011Row := ⟨[(25, (1 : Int)), (27, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row79 : Erdos1011Row := ⟨[(26, (1 : Int)), (27, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row91 : Erdos1011Row := ⟨[(35, (1 : Int)), (37, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row93 : Erdos1011Row := ⟨[(35, (1 : Int)), (39, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk2 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row65,n41SharedS10A5L5R253J101T4Kind0Row66,n41SharedS10A5L5R253J101T4Kind0Row67,n41SharedS10A5L5R253J101T4Kind0Row69,n41SharedS10A5L5R253J101T4Kind0Row72,n41SharedS10A5L5R253J101T4Kind0Row76,n41SharedS10A5L5R253J101T4Kind0Row79,n41SharedS10A5L5R253J101T4Kind0Row85,n41SharedS10A5L5R253J101T4Kind0Row86,n41SharedS10A5L5R253J101T4Kind0Row87,n41SharedS10A5L5R253J101T4Kind0Row91,n41SharedS10A5L5R253J101T4Kind0Row93]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk2_eq : n41SharedS10A5L5R253J101T4Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [65, 66, 67, 69, 72, 76, 79, 85, 86, 87, 91, 93] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk2_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row65_sub : n41SharedS10A5L5R253J101T4Kind0Row65 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row65_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row66_sub : n41SharedS10A5L5R253J101T4Kind0Row66 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row66_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row67_sub : n41SharedS10A5L5R253J101T4Kind0Row67 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row67_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row69_sub : n41SharedS10A5L5R253J101T4Kind0Row69 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row69_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row72_sub : n41SharedS10A5L5R253J101T4Kind0Row72 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row72_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row76_sub : n41SharedS10A5L5R253J101T4Kind0Row76 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row76_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row79_sub : n41SharedS10A5L5R253J101T4Kind0Row79 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row79_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row85_sub : n41SharedS10A5L5R253J101T4Kind0Row85 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row85_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row86_sub : n41SharedS10A5L5R253J101T4Kind0Row86 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row86_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row87_sub : n41SharedS10A5L5R253J101T4Kind0Row87 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row87_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row91_sub : n41SharedS10A5L5R253J101T4Kind0Row91 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row91_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row93_sub : n41SharedS10A5L5R253J101T4Kind0Row93 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row93_sub
end ProofLab.Erdos1011N41
