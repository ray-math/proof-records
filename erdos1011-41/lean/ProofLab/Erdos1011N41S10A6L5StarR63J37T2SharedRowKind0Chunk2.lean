import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row52 : Erdos1011Row := ⟨[(14, (1 : Int)), (18, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row53 : Erdos1011Row := ⟨[(14, (1 : Int)), (19, (1 : Int)), (49, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row54 : Erdos1011Row := ⟨[(15, (1 : Int)), (16, (1 : Int)), (56, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row55 : Erdos1011Row := ⟨[(15, (1 : Int)), (17, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row56 : Erdos1011Row := ⟨[(15, (1 : Int)), (18, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row57 : Erdos1011Row := ⟨[(15, (1 : Int)), (19, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row64 : Erdos1011Row := ⟨[(24, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row66 : Erdos1011Row := ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row67 : Erdos1011Row := ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row68 : Erdos1011Row := ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk2 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row52,n41SharedS10A6L5StarR63J37T2Kind0Row53,n41SharedS10A6L5StarR63J37T2Kind0Row54,n41SharedS10A6L5StarR63J37T2Kind0Row55,n41SharedS10A6L5StarR63J37T2Kind0Row56,n41SharedS10A6L5StarR63J37T2Kind0Row57,n41SharedS10A6L5StarR63J37T2Kind0Row64,n41SharedS10A6L5StarR63J37T2Kind0Row66,n41SharedS10A6L5StarR63J37T2Kind0Row67,n41SharedS10A6L5StarR63J37T2Kind0Row68,n41SharedS10A6L5StarR63J37T2Kind0Row69,n41SharedS10A6L5StarR63J37T2Kind0Row85]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk2_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [52, 53, 54, 55, 56, 57, 64, 66, 67, 68, 69, 85] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk2, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row52_sub : n41SharedS10A6L5StarR63J37T2Kind0Row52 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row52_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row53_sub : n41SharedS10A6L5StarR63J37T2Kind0Row53 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row53_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row54_sub : n41SharedS10A6L5StarR63J37T2Kind0Row54 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row54_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row55_sub : n41SharedS10A6L5StarR63J37T2Kind0Row55 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row55_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row56_sub : n41SharedS10A6L5StarR63J37T2Kind0Row56 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row56_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row57_sub : n41SharedS10A6L5StarR63J37T2Kind0Row57 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row57_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row64_sub : n41SharedS10A6L5StarR63J37T2Kind0Row64 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row64_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row66_sub : n41SharedS10A6L5StarR63J37T2Kind0Row66 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row66_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row67_sub : n41SharedS10A6L5StarR63J37T2Kind0Row67 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row67_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row68_sub : n41SharedS10A6L5StarR63J37T2Kind0Row68 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row68_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row69_sub : n41SharedS10A6L5StarR63J37T2Kind0Row69 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row69_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row85_sub : n41SharedS10A6L5StarR63J37T2Kind0Row85 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row85_sub
end ProofLab.Erdos1011N41
