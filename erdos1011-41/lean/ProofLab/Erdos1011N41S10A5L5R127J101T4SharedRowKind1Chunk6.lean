import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind1Row104 : Erdos1011Row := ⟨[(1545, (1 : Int)), (521, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row105 : Erdos1011Row := ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row106 : Erdos1011Row := ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row107 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row108 : Erdos1011Row := ⟨[(1556, (1 : Int)), (532, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row109 : Erdos1011Row := ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row110 : Erdos1011Row := ⟨[(1560, (1 : Int)), (536, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row112 : Erdos1011Row := ⟨[(1573, (1 : Int)), (549, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row113 : Erdos1011Row := ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row115 : Erdos1011Row := ⟨[(1577, (1 : Int)), (553, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row116 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row117 : Erdos1011Row := ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind1Chunk6 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind1Row104,n41SharedS10A5L5R127J101T4Kind1Row105,n41SharedS10A5L5R127J101T4Kind1Row106,n41SharedS10A5L5R127J101T4Kind1Row107,n41SharedS10A5L5R127J101T4Kind1Row108,n41SharedS10A5L5R127J101T4Kind1Row109,n41SharedS10A5L5R127J101T4Kind1Row110,n41SharedS10A5L5R127J101T4Kind1Row112,n41SharedS10A5L5R127J101T4Kind1Row113,n41SharedS10A5L5R127J101T4Kind1Row115,n41SharedS10A5L5R127J101T4Kind1Row116,n41SharedS10A5L5R127J101T4Kind1Row117]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind1Chunk6_eq : n41SharedS10A5L5R127J101T4Kind1Chunk6 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind1Chunk6_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind1Chunk6, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind1Chunk6_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind1Row104_sub : n41SharedS10A5L5R127J101T4Kind1Row104 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind1Row104_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row105_sub : n41SharedS10A5L5R127J101T4Kind1Row105 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind1Row105_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row106_sub : n41SharedS10A5L5R127J101T4Kind1Row106 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row106_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row107_sub : n41SharedS10A5L5R127J101T4Kind1Row107 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row107_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row108_sub : n41SharedS10A5L5R127J101T4Kind1Row108 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row108_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row109_sub : n41SharedS10A5L5R127J101T4Kind1Row109 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row109_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row110_sub : n41SharedS10A5L5R127J101T4Kind1Row110 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row110_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row112_sub : n41SharedS10A5L5R127J101T4Kind1Row112 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row112_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row113_sub : n41SharedS10A5L5R127J101T4Kind1Row113 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row113_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row115_sub : n41SharedS10A5L5R127J101T4Kind1Row115 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row115_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row116_sub : n41SharedS10A5L5R127J101T4Kind1Row116 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row116_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row117_sub : n41SharedS10A5L5R127J101T4Kind1Row117 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row117_sub
end ProofLab.Erdos1011N41
