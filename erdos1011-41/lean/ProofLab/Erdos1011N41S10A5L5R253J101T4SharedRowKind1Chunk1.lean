import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind1Row24 : Erdos1011Row := ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row27 : Erdos1011Row := ⟨[(1382, (1 : Int)), (358, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row41 : Erdos1011Row := ⟨[(1420, (1 : Int)), (396, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row42 : Erdos1011Row := ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row43 : Erdos1011Row := ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row44 : Erdos1011Row := ⟨[(1428, (1 : Int)), (404, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row52 : Erdos1011Row := ⟨[(1452, (1 : Int)), (428, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row53 : Erdos1011Row := ⟨[(1453, (1 : Int)), (429, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row54 : Erdos1011Row := ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row63 : Erdos1011Row := ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row64 : Erdos1011Row := ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row65 : Erdos1011Row := ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind1Chunk1 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind1Row24,n41SharedS10A5L5R253J101T4Kind1Row27,n41SharedS10A5L5R253J101T4Kind1Row41,n41SharedS10A5L5R253J101T4Kind1Row42,n41SharedS10A5L5R253J101T4Kind1Row43,n41SharedS10A5L5R253J101T4Kind1Row44,n41SharedS10A5L5R253J101T4Kind1Row52,n41SharedS10A5L5R253J101T4Kind1Row53,n41SharedS10A5L5R253J101T4Kind1Row54,n41SharedS10A5L5R253J101T4Kind1Row63,n41SharedS10A5L5R253J101T4Kind1Row64,n41SharedS10A5L5R253J101T4Kind1Row65]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind1Chunk1_eq : n41SharedS10A5L5R253J101T4Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [24, 27, 41, 42, 43, 44, 52, 53, 54, 63, 64, 65] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind1Chunk1_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind1Chunk1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind1Chunk1_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind1Row24_sub : n41SharedS10A5L5R253J101T4Kind1Row24 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind1Row24_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row27_sub : n41SharedS10A5L5R253J101T4Kind1Row27 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind1Row27_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row41_sub : n41SharedS10A5L5R253J101T4Kind1Row41 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row41_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row42_sub : n41SharedS10A5L5R253J101T4Kind1Row42 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row42_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row43_sub : n41SharedS10A5L5R253J101T4Kind1Row43 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row43_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row44_sub : n41SharedS10A5L5R253J101T4Kind1Row44 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row44_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row52_sub : n41SharedS10A5L5R253J101T4Kind1Row52 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row52_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row53_sub : n41SharedS10A5L5R253J101T4Kind1Row53 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row53_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row54_sub : n41SharedS10A5L5R253J101T4Kind1Row54 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row54_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row63_sub : n41SharedS10A5L5R253J101T4Kind1Row63 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row63_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row64_sub : n41SharedS10A5L5R253J101T4Kind1Row64 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row64_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row65_sub : n41SharedS10A5L5R253J101T4Kind1Row65 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row65_sub
end ProofLab.Erdos1011N41
