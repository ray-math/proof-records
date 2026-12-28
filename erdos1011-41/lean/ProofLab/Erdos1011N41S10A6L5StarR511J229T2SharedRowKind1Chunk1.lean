import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind1Row33 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row36 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row39 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row40 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row41 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row42 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row43 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row44 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row51 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row52 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row53 : Erdos1011Row := ⟨[(1780, (1 : Int)), (756, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind1Row54 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind1Chunk1 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind1Row33,n41SharedS10A6L5StarR511J229T2Kind1Row36,n41SharedS10A6L5StarR511J229T2Kind1Row39,n41SharedS10A6L5StarR511J229T2Kind1Row40,n41SharedS10A6L5StarR511J229T2Kind1Row41,n41SharedS10A6L5StarR511J229T2Kind1Row42,n41SharedS10A6L5StarR511J229T2Kind1Row43,n41SharedS10A6L5StarR511J229T2Kind1Row44,n41SharedS10A6L5StarR511J229T2Kind1Row51,n41SharedS10A6L5StarR511J229T2Kind1Row52,n41SharedS10A6L5StarR511J229T2Kind1Row53,n41SharedS10A6L5StarR511J229T2Kind1Row54]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk1_eq : n41SharedS10A6L5StarR511J229T2Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 511 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 511)) [33, 36, 39, 40, 41, 42, 43, 44, 51, 52, 53, 54] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind1Chunk1, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind1Chunk1_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind1Row33_sub : n41SharedS10A6L5StarR511J229T2Kind1Row33 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row33_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row36_sub : n41SharedS10A6L5StarR511J229T2Kind1Row36 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row36_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row39_sub : n41SharedS10A6L5StarR511J229T2Kind1Row39 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row39_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row40_sub : n41SharedS10A6L5StarR511J229T2Kind1Row40 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row40_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row41_sub : n41SharedS10A6L5StarR511J229T2Kind1Row41 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row41_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row42_sub : n41SharedS10A6L5StarR511J229T2Kind1Row42 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row42_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row43_sub : n41SharedS10A6L5StarR511J229T2Kind1Row43 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row43_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row44_sub : n41SharedS10A6L5StarR511J229T2Kind1Row44 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row44_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row51_sub : n41SharedS10A6L5StarR511J229T2Kind1Row51 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row51_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row52_sub : n41SharedS10A6L5StarR511J229T2Kind1Row52 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row52_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row53_sub : n41SharedS10A6L5StarR511J229T2Kind1Row53 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row53_sub
theorem n41SharedS10A6L5StarR511J229T2Kind1Row54_sub : n41SharedS10A6L5StarR511J229T2Kind1Row54 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind1Row54_sub
end ProofLab.Erdos1011N41
