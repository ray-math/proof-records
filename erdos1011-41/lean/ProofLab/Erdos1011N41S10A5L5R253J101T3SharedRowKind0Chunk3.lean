import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row72 : Erdos1011Row := ⟨[(24, (1 : Int)), (27, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row76 : Erdos1011Row := ⟨[(25, (1 : Int)), (27, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row79 : Erdos1011Row := ⟨[(26, (1 : Int)), (27, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row82 : Erdos1011Row := ⟨[(27, (1 : Int)), (28, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row83 : Erdos1011Row := ⟨[(27, (1 : Int)), (29, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row91 : Erdos1011Row := ⟨[(35, (1 : Int)), (37, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row94 : Erdos1011Row := ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk3 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row69,n41SharedS10A5L5R253J101T3Kind0Row72,n41SharedS10A5L5R253J101T3Kind0Row76,n41SharedS10A5L5R253J101T3Kind0Row79,n41SharedS10A5L5R253J101T3Kind0Row82,n41SharedS10A5L5R253J101T3Kind0Row83,n41SharedS10A5L5R253J101T3Kind0Row85,n41SharedS10A5L5R253J101T3Kind0Row86,n41SharedS10A5L5R253J101T3Kind0Row87,n41SharedS10A5L5R253J101T3Kind0Row91,n41SharedS10A5L5R253J101T3Kind0Row94,n41SharedS10A5L5R253J101T3Kind0Row95]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk3_eq : n41SharedS10A5L5R253J101T3Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [69, 72, 76, 79, 82, 83, 85, 86, 87, 91, 94, 95] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk3_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row69_sub : n41SharedS10A5L5R253J101T3Kind0Row69 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row69_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row72_sub : n41SharedS10A5L5R253J101T3Kind0Row72 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row72_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row76_sub : n41SharedS10A5L5R253J101T3Kind0Row76 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row76_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row79_sub : n41SharedS10A5L5R253J101T3Kind0Row79 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row79_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row82_sub : n41SharedS10A5L5R253J101T3Kind0Row82 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row82_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row83_sub : n41SharedS10A5L5R253J101T3Kind0Row83 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row83_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row85_sub : n41SharedS10A5L5R253J101T3Kind0Row85 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row85_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row86_sub : n41SharedS10A5L5R253J101T3Kind0Row86 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row86_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row87_sub : n41SharedS10A5L5R253J101T3Kind0Row87 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row87_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row91_sub : n41SharedS10A5L5R253J101T3Kind0Row91 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row91_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row94_sub : n41SharedS10A5L5R253J101T3Kind0Row94 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row94_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row95_sub : n41SharedS10A5L5R253J101T3Kind0Row95 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row95_sub
end ProofLab.Erdos1011N41
