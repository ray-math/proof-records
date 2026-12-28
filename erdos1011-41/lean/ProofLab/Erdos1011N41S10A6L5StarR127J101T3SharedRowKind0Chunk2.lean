import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row49 : Erdos1011Row := ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row50 : Erdos1011Row := ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row55 : Erdos1011Row := ⟨[(15, (1 : Int)), (17, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row56 : Erdos1011Row := ⟨[(15, (1 : Int)), (18, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row57 : Erdos1011Row := ⟨[(15, (1 : Int)), (19, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row58 : Erdos1011Row := ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row59 : Erdos1011Row := ⟨[(16, (1 : Int)), (18, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row60 : Erdos1011Row := ⟨[(16, (1 : Int)), (19, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row64 : Erdos1011Row := ⟨[(24, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row67 : Erdos1011Row := ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row68 : Erdos1011Row := ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk2 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row49,n41SharedS10A6L5StarR127J101T3Kind0Row50,n41SharedS10A6L5StarR127J101T3Kind0Row55,n41SharedS10A6L5StarR127J101T3Kind0Row56,n41SharedS10A6L5StarR127J101T3Kind0Row57,n41SharedS10A6L5StarR127J101T3Kind0Row58,n41SharedS10A6L5StarR127J101T3Kind0Row59,n41SharedS10A6L5StarR127J101T3Kind0Row60,n41SharedS10A6L5StarR127J101T3Kind0Row64,n41SharedS10A6L5StarR127J101T3Kind0Row67,n41SharedS10A6L5StarR127J101T3Kind0Row68,n41SharedS10A6L5StarR127J101T3Kind0Row69]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk2_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [49, 50, 55, 56, 57, 58, 59, 60, 64, 67, 68, 69] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk2, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row49_sub : n41SharedS10A6L5StarR127J101T3Kind0Row49 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row49_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row50_sub : n41SharedS10A6L5StarR127J101T3Kind0Row50 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row50_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row55_sub : n41SharedS10A6L5StarR127J101T3Kind0Row55 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row55_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row56_sub : n41SharedS10A6L5StarR127J101T3Kind0Row56 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row56_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row57_sub : n41SharedS10A6L5StarR127J101T3Kind0Row57 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row57_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row58_sub : n41SharedS10A6L5StarR127J101T3Kind0Row58 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row58_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row59_sub : n41SharedS10A6L5StarR127J101T3Kind0Row59 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row59_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row60_sub : n41SharedS10A6L5StarR127J101T3Kind0Row60 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row60_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row64_sub : n41SharedS10A6L5StarR127J101T3Kind0Row64 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row64_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row67_sub : n41SharedS10A6L5StarR127J101T3Kind0Row67 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row67_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row68_sub : n41SharedS10A6L5StarR127J101T3Kind0Row68 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row68_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row69_sub : n41SharedS10A6L5StarR127J101T3Kind0Row69 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row69_sub
end ProofLab.Erdos1011N41
