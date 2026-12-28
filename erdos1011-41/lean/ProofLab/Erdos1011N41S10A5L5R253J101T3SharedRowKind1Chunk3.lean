import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind1Row60 : Erdos1011Row := ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row62 : Erdos1011Row := ⟨[(1481, (1 : Int)), (457, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row63 : Erdos1011Row := ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row64 : Erdos1011Row := ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row65 : Erdos1011Row := ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row67 : Erdos1011Row := ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row68 : Erdos1011Row := ⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row70 : Erdos1011Row := ⟨[(1509, (1 : Int)), (485, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row72 : Erdos1011Row := ⟨[(1512, (1 : Int)), (488, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row73 : Erdos1011Row := ⟨[(1513, (1 : Int)), (489, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row75 : Erdos1011Row := ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row79 : Erdos1011Row := ⟨[(1528, (1 : Int)), (504, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind1Chunk3 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind1Row60,n41SharedS10A5L5R253J101T3Kind1Row62,n41SharedS10A5L5R253J101T3Kind1Row63,n41SharedS10A5L5R253J101T3Kind1Row64,n41SharedS10A5L5R253J101T3Kind1Row65,n41SharedS10A5L5R253J101T3Kind1Row67,n41SharedS10A5L5R253J101T3Kind1Row68,n41SharedS10A5L5R253J101T3Kind1Row70,n41SharedS10A5L5R253J101T3Kind1Row72,n41SharedS10A5L5R253J101T3Kind1Row73,n41SharedS10A5L5R253J101T3Kind1Row75,n41SharedS10A5L5R253J101T3Kind1Row79]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind1Chunk3_eq : n41SharedS10A5L5R253J101T3Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 5 253 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [60, 62, 63, 64, 65, 67, 68, 70, 72, 73, 75, 79] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind1Chunk3_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind1Chunk3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind1Chunk3_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind1Row60_sub : n41SharedS10A5L5R253J101T3Kind1Row60 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind1Row60_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row62_sub : n41SharedS10A5L5R253J101T3Kind1Row62 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind1Row62_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row63_sub : n41SharedS10A5L5R253J101T3Kind1Row63 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row63_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row64_sub : n41SharedS10A5L5R253J101T3Kind1Row64 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row64_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row65_sub : n41SharedS10A5L5R253J101T3Kind1Row65 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row65_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row67_sub : n41SharedS10A5L5R253J101T3Kind1Row67 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row67_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row68_sub : n41SharedS10A5L5R253J101T3Kind1Row68 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row68_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row70_sub : n41SharedS10A5L5R253J101T3Kind1Row70 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row70_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row72_sub : n41SharedS10A5L5R253J101T3Kind1Row72 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row72_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row73_sub : n41SharedS10A5L5R253J101T3Kind1Row73 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row73_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row75_sub : n41SharedS10A5L5R253J101T3Kind1Row75 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row75_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row79_sub : n41SharedS10A5L5R253J101T3Kind1Row79 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row79_sub
end ProofLab.Erdos1011N41
