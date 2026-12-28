import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row39 : Erdos1011Row := ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row40 : Erdos1011Row := ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row41 : Erdos1011Row := ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row42 : Erdos1011Row := ⟨[(19, (1 : Int)), (29, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row49 : Erdos1011Row := ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row50 : Erdos1011Row := ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row51 : Erdos1011Row := ⟨[(14, (1 : Int)), (17, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row56 : Erdos1011Row := ⟨[(15, (1 : Int)), (18, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row59 : Erdos1011Row := ⟨[(16, (1 : Int)), (18, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row60 : Erdos1011Row := ⟨[(16, (1 : Int)), (19, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row61 : Erdos1011Row := ⟨[(17, (1 : Int)), (18, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row62 : Erdos1011Row := ⟨[(17, (1 : Int)), (19, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk1 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row39,n41SharedS10A6L5StarR255J229T3Kind0Row40,n41SharedS10A6L5StarR255J229T3Kind0Row41,n41SharedS10A6L5StarR255J229T3Kind0Row42,n41SharedS10A6L5StarR255J229T3Kind0Row49,n41SharedS10A6L5StarR255J229T3Kind0Row50,n41SharedS10A6L5StarR255J229T3Kind0Row51,n41SharedS10A6L5StarR255J229T3Kind0Row56,n41SharedS10A6L5StarR255J229T3Kind0Row59,n41SharedS10A6L5StarR255J229T3Kind0Row60,n41SharedS10A6L5StarR255J229T3Kind0Row61,n41SharedS10A6L5StarR255J229T3Kind0Row62]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk1_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [39, 40, 41, 42, 49, 50, 51, 56, 59, 60, 61, 62] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk1, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row39_sub : n41SharedS10A6L5StarR255J229T3Kind0Row39 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row39_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row40_sub : n41SharedS10A6L5StarR255J229T3Kind0Row40 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row40_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row41_sub : n41SharedS10A6L5StarR255J229T3Kind0Row41 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row41_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row42_sub : n41SharedS10A6L5StarR255J229T3Kind0Row42 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row42_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row49_sub : n41SharedS10A6L5StarR255J229T3Kind0Row49 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row49_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row50_sub : n41SharedS10A6L5StarR255J229T3Kind0Row50 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row50_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row51_sub : n41SharedS10A6L5StarR255J229T3Kind0Row51 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row51_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row56_sub : n41SharedS10A6L5StarR255J229T3Kind0Row56 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row56_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row59_sub : n41SharedS10A6L5StarR255J229T3Kind0Row59 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row59_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row60_sub : n41SharedS10A6L5StarR255J229T3Kind0Row60 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row60_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row61_sub : n41SharedS10A6L5StarR255J229T3Kind0Row61 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row61_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row62_sub : n41SharedS10A6L5StarR255J229T3Kind0Row62 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row62_sub
end ProofLab.Erdos1011N41
