import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind1Row72 : Erdos1011Row := ⟨[(1512, (1 : Int)), (488, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row73 : Erdos1011Row := ⟨[(1513, (1 : Int)), (489, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row79 : Erdos1011Row := ⟨[(1528, (1 : Int)), (504, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row80 : Erdos1011Row := ⟨[(1540, (1 : Int)), (516, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row81 : Erdos1011Row := ⟨[(1541, (1 : Int)), (517, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row82 : Erdos1011Row := ⟨[(1542, (1 : Int)), (518, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row83 : Erdos1011Row := ⟨[(1544, (1 : Int)), (520, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row84 : Erdos1011Row := ⟨[(1545, (1 : Int)), (521, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row85 : Erdos1011Row := ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row86 : Erdos1011Row := ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row87 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row88 : Erdos1011Row := ⟨[(1556, (1 : Int)), (532, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind1Chunk2 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind1Row72,n41SharedS10A5L5R253J101T4Kind1Row73,n41SharedS10A5L5R253J101T4Kind1Row79,n41SharedS10A5L5R253J101T4Kind1Row80,n41SharedS10A5L5R253J101T4Kind1Row81,n41SharedS10A5L5R253J101T4Kind1Row82,n41SharedS10A5L5R253J101T4Kind1Row83,n41SharedS10A5L5R253J101T4Kind1Row84,n41SharedS10A5L5R253J101T4Kind1Row85,n41SharedS10A5L5R253J101T4Kind1Row86,n41SharedS10A5L5R253J101T4Kind1Row87,n41SharedS10A5L5R253J101T4Kind1Row88]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind1Chunk2_eq : n41SharedS10A5L5R253J101T4Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [72, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind1Chunk2_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind1Chunk2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind1Chunk2_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind1Row72_sub : n41SharedS10A5L5R253J101T4Kind1Row72 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind1Row72_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row73_sub : n41SharedS10A5L5R253J101T4Kind1Row73 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind1Row73_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row79_sub : n41SharedS10A5L5R253J101T4Kind1Row79 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row79_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row80_sub : n41SharedS10A5L5R253J101T4Kind1Row80 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row80_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row81_sub : n41SharedS10A5L5R253J101T4Kind1Row81 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row81_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row82_sub : n41SharedS10A5L5R253J101T4Kind1Row82 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row82_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row83_sub : n41SharedS10A5L5R253J101T4Kind1Row83 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row83_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row84_sub : n41SharedS10A5L5R253J101T4Kind1Row84 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row84_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row85_sub : n41SharedS10A5L5R253J101T4Kind1Row85 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row85_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row86_sub : n41SharedS10A5L5R253J101T4Kind1Row86 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row86_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row87_sub : n41SharedS10A5L5R253J101T4Kind1Row87 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row87_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row88_sub : n41SharedS10A5L5R253J101T4Kind1Row88 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row88_sub
end ProofLab.Erdos1011N41
