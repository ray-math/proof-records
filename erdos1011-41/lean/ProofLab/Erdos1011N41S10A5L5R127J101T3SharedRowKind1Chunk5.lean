import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind1Row74 : Erdos1011Row := ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row75 : Erdos1011Row := ⟨[(1460, (1 : Int)), (436, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row76 : Erdos1011Row := ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row77 : Erdos1011Row := ⟨[(1464, (1 : Int)), (440, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row79 : Erdos1011Row := ⟨[(1477, (1 : Int)), (453, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row80 : Erdos1011Row := ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row81 : Erdos1011Row := ⟨[(1480, (1 : Int)), (456, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row82 : Erdos1011Row := ⟨[(1481, (1 : Int)), (457, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row83 : Erdos1011Row := ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row84 : Erdos1011Row := ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row85 : Erdos1011Row := ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row86 : Erdos1011Row := ⟨[(1492, (1 : Int)), (468, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind1Chunk5 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind1Row74,n41SharedS10A5L5R127J101T3Kind1Row75,n41SharedS10A5L5R127J101T3Kind1Row76,n41SharedS10A5L5R127J101T3Kind1Row77,n41SharedS10A5L5R127J101T3Kind1Row79,n41SharedS10A5L5R127J101T3Kind1Row80,n41SharedS10A5L5R127J101T3Kind1Row81,n41SharedS10A5L5R127J101T3Kind1Row82,n41SharedS10A5L5R127J101T3Kind1Row83,n41SharedS10A5L5R127J101T3Kind1Row84,n41SharedS10A5L5R127J101T3Kind1Row85,n41SharedS10A5L5R127J101T3Kind1Row86]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind1Chunk5_eq : n41SharedS10A5L5R127J101T3Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind1Chunk5_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind1Chunk5, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind1Chunk5_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind1Row74_sub : n41SharedS10A5L5R127J101T3Kind1Row74 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind1Row74_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row75_sub : n41SharedS10A5L5R127J101T3Kind1Row75 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind1Row75_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row76_sub : n41SharedS10A5L5R127J101T3Kind1Row76 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row76_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row77_sub : n41SharedS10A5L5R127J101T3Kind1Row77 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row77_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row79_sub : n41SharedS10A5L5R127J101T3Kind1Row79 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row79_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row80_sub : n41SharedS10A5L5R127J101T3Kind1Row80 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row80_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row81_sub : n41SharedS10A5L5R127J101T3Kind1Row81 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row81_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row82_sub : n41SharedS10A5L5R127J101T3Kind1Row82 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row82_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row83_sub : n41SharedS10A5L5R127J101T3Kind1Row83 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row83_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row84_sub : n41SharedS10A5L5R127J101T3Kind1Row84 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row84_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row85_sub : n41SharedS10A5L5R127J101T3Kind1Row85 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row85_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row86_sub : n41SharedS10A5L5R127J101T3Kind1Row86 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row86_sub
end ProofLab.Erdos1011N41
