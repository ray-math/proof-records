import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row42 : Erdos1011Row := ⟨[(19, (1 : Int)), (29, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row49 : Erdos1011Row := ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row50 : Erdos1011Row := ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row51 : Erdos1011Row := ⟨[(14, (1 : Int)), (17, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row57 : Erdos1011Row := ⟨[(15, (1 : Int)), (19, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row60 : Erdos1011Row := ⟨[(16, (1 : Int)), (19, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row62 : Erdos1011Row := ⟨[(17, (1 : Int)), (19, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row64 : Erdos1011Row := ⟨[(24, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk1 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row42,n41SharedS10A6L5StarR255J229T4Kind0Row49,n41SharedS10A6L5StarR255J229T4Kind0Row50,n41SharedS10A6L5StarR255J229T4Kind0Row51,n41SharedS10A6L5StarR255J229T4Kind0Row57,n41SharedS10A6L5StarR255J229T4Kind0Row60,n41SharedS10A6L5StarR255J229T4Kind0Row62,n41SharedS10A6L5StarR255J229T4Kind0Row64,n41SharedS10A6L5StarR255J229T4Kind0Row69,n41SharedS10A6L5StarR255J229T4Kind0Row85,n41SharedS10A6L5StarR255J229T4Kind0Row86,n41SharedS10A6L5StarR255J229T4Kind0Row87]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk1_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [42, 49, 50, 51, 57, 60, 62, 64, 69, 85, 86, 87] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk1, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row42_sub : n41SharedS10A6L5StarR255J229T4Kind0Row42 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row42_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row49_sub : n41SharedS10A6L5StarR255J229T4Kind0Row49 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row49_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row50_sub : n41SharedS10A6L5StarR255J229T4Kind0Row50 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row50_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row51_sub : n41SharedS10A6L5StarR255J229T4Kind0Row51 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row51_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row57_sub : n41SharedS10A6L5StarR255J229T4Kind0Row57 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row57_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row60_sub : n41SharedS10A6L5StarR255J229T4Kind0Row60 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row60_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row62_sub : n41SharedS10A6L5StarR255J229T4Kind0Row62 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row62_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row64_sub : n41SharedS10A6L5StarR255J229T4Kind0Row64 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row64_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row69_sub : n41SharedS10A6L5StarR255J229T4Kind0Row69 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row69_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row85_sub : n41SharedS10A6L5StarR255J229T4Kind0Row85 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row85_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row86_sub : n41SharedS10A6L5StarR255J229T4Kind0Row86 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row86_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row87_sub : n41SharedS10A6L5StarR255J229T4Kind0Row87 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row87_sub
end ProofLab.Erdos1011N41
