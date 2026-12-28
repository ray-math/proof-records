import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind1Row166 : Erdos1011Row := ⟨[(1732, (1 : Int)), (708, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row167 : Erdos1011Row := ⟨[(1733, (1 : Int)), (709, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row168 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row169 : Erdos1011Row := ⟨[(1736, (1 : Int)), (712, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row170 : Erdos1011Row := ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row171 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row172 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row173 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row174 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row175 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row176 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row178 : Erdos1011Row := ⟨[(1765, (1 : Int)), (741, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind1Chunk7 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind1Row166,n41SharedS10A6L5StarR127J101T4Kind1Row167,n41SharedS10A6L5StarR127J101T4Kind1Row168,n41SharedS10A6L5StarR127J101T4Kind1Row169,n41SharedS10A6L5StarR127J101T4Kind1Row170,n41SharedS10A6L5StarR127J101T4Kind1Row171,n41SharedS10A6L5StarR127J101T4Kind1Row172,n41SharedS10A6L5StarR127J101T4Kind1Row173,n41SharedS10A6L5StarR127J101T4Kind1Row174,n41SharedS10A6L5StarR127J101T4Kind1Row175,n41SharedS10A6L5StarR127J101T4Kind1Row176,n41SharedS10A6L5StarR127J101T4Kind1Row178]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk7_eq : n41SharedS10A6L5StarR127J101T4Kind1Chunk7 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 178] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind1Chunk7, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind1Chunk7_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind1Row166_sub : n41SharedS10A6L5StarR127J101T4Kind1Row166 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row166_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row167_sub : n41SharedS10A6L5StarR127J101T4Kind1Row167 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row167_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row168_sub : n41SharedS10A6L5StarR127J101T4Kind1Row168 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row168_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row169_sub : n41SharedS10A6L5StarR127J101T4Kind1Row169 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row169_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row170_sub : n41SharedS10A6L5StarR127J101T4Kind1Row170 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row170_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row171_sub : n41SharedS10A6L5StarR127J101T4Kind1Row171 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row171_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row172_sub : n41SharedS10A6L5StarR127J101T4Kind1Row172 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row172_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row173_sub : n41SharedS10A6L5StarR127J101T4Kind1Row173 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row173_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row174_sub : n41SharedS10A6L5StarR127J101T4Kind1Row174 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row174_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row175_sub : n41SharedS10A6L5StarR127J101T4Kind1Row175 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row175_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row176_sub : n41SharedS10A6L5StarR127J101T4Kind1Row176 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row176_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row178_sub : n41SharedS10A6L5StarR127J101T4Kind1Row178 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row178_sub
end ProofLab.Erdos1011N41
