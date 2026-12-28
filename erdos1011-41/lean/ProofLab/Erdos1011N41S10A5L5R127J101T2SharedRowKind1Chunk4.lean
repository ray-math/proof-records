import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind1Row86 : Erdos1011Row := ⟨[(1492, (1 : Int)), (468, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row87 : Erdos1011Row := ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row88 : Erdos1011Row := ⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row93 : Erdos1011Row := ⟨[(1513, (1 : Int)), (489, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row95 : Erdos1011Row := ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row99 : Erdos1011Row := ⟨[(1528, (1 : Int)), (504, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row101 : Erdos1011Row := ⟨[(1541, (1 : Int)), (517, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row104 : Erdos1011Row := ⟨[(1545, (1 : Int)), (521, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row105 : Erdos1011Row := ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row106 : Erdos1011Row := ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row107 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row108 : Erdos1011Row := ⟨[(1556, (1 : Int)), (532, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind1Chunk4 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind1Row86,n41SharedS10A5L5R127J101T2Kind1Row87,n41SharedS10A5L5R127J101T2Kind1Row88,n41SharedS10A5L5R127J101T2Kind1Row93,n41SharedS10A5L5R127J101T2Kind1Row95,n41SharedS10A5L5R127J101T2Kind1Row99,n41SharedS10A5L5R127J101T2Kind1Row101,n41SharedS10A5L5R127J101T2Kind1Row104,n41SharedS10A5L5R127J101T2Kind1Row105,n41SharedS10A5L5R127J101T2Kind1Row106,n41SharedS10A5L5R127J101T2Kind1Row107,n41SharedS10A5L5R127J101T2Kind1Row108]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind1Chunk4_eq : n41SharedS10A5L5R127J101T2Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [86, 87, 88, 93, 95, 99, 101, 104, 105, 106, 107, 108] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind1Chunk4_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind1Chunk4, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind1Chunk4_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind1Row86_sub : n41SharedS10A5L5R127J101T2Kind1Row86 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind1Row86_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row87_sub : n41SharedS10A5L5R127J101T2Kind1Row87 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind1Row87_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row88_sub : n41SharedS10A5L5R127J101T2Kind1Row88 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row88_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row93_sub : n41SharedS10A5L5R127J101T2Kind1Row93 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row93_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row95_sub : n41SharedS10A5L5R127J101T2Kind1Row95 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row95_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row99_sub : n41SharedS10A5L5R127J101T2Kind1Row99 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row99_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row101_sub : n41SharedS10A5L5R127J101T2Kind1Row101 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row101_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row104_sub : n41SharedS10A5L5R127J101T2Kind1Row104 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row104_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row105_sub : n41SharedS10A5L5R127J101T2Kind1Row105 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row105_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row106_sub : n41SharedS10A5L5R127J101T2Kind1Row106 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row106_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row107_sub : n41SharedS10A5L5R127J101T2Kind1Row107 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row107_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row108_sub : n41SharedS10A5L5R127J101T2Kind1Row108 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row108_sub
end ProofLab.Erdos1011N41
