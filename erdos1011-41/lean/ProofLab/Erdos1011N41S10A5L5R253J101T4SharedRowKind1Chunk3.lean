import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind1Row89 : Erdos1011Row := ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row90 : Erdos1011Row := ⟨[(1560, (1 : Int)), (536, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row91 : Erdos1011Row := ⟨[(1572, (1 : Int)), (548, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row92 : Erdos1011Row := ⟨[(1573, (1 : Int)), (549, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row93 : Erdos1011Row := ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row94 : Erdos1011Row := ⟨[(1576, (1 : Int)), (552, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row95 : Erdos1011Row := ⟨[(1577, (1 : Int)), (553, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row96 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row97 : Erdos1011Row := ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row98 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row99 : Erdos1011Row := ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row100 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind1Chunk3 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind1Row89,n41SharedS10A5L5R253J101T4Kind1Row90,n41SharedS10A5L5R253J101T4Kind1Row91,n41SharedS10A5L5R253J101T4Kind1Row92,n41SharedS10A5L5R253J101T4Kind1Row93,n41SharedS10A5L5R253J101T4Kind1Row94,n41SharedS10A5L5R253J101T4Kind1Row95,n41SharedS10A5L5R253J101T4Kind1Row96,n41SharedS10A5L5R253J101T4Kind1Row97,n41SharedS10A5L5R253J101T4Kind1Row98,n41SharedS10A5L5R253J101T4Kind1Row99,n41SharedS10A5L5R253J101T4Kind1Row100]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind1Chunk3_eq : n41SharedS10A5L5R253J101T4Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind1Chunk3_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind1Chunk3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind1Chunk3_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind1Row89_sub : n41SharedS10A5L5R253J101T4Kind1Row89 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind1Row89_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row90_sub : n41SharedS10A5L5R253J101T4Kind1Row90 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind1Row90_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row91_sub : n41SharedS10A5L5R253J101T4Kind1Row91 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row91_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row92_sub : n41SharedS10A5L5R253J101T4Kind1Row92 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row92_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row93_sub : n41SharedS10A5L5R253J101T4Kind1Row93 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row93_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row94_sub : n41SharedS10A5L5R253J101T4Kind1Row94 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row94_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row95_sub : n41SharedS10A5L5R253J101T4Kind1Row95 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row95_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row96_sub : n41SharedS10A5L5R253J101T4Kind1Row96 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row96_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row97_sub : n41SharedS10A5L5R253J101T4Kind1Row97 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row97_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row98_sub : n41SharedS10A5L5R253J101T4Kind1Row98 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row98_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row99_sub : n41SharedS10A5L5R253J101T4Kind1Row99 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row99_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row100_sub : n41SharedS10A5L5R253J101T4Kind1Row100 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row100_sub
end ProofLab.Erdos1011N41
