import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind1Row116 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row117 : Erdos1011Row := ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row118 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row119 : Erdos1011Row := ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row120 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row121 : Erdos1011Row := ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row124 : Erdos1011Row := ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row127 : Erdos1011Row := ⟨[(1612, (1 : Int)), (588, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row128 : Erdos1011Row := ⟨[(1613, (1 : Int)), (589, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row129 : Erdos1011Row := ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row130 : Erdos1011Row := ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row131 : Erdos1011Row := ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind1Chunk4 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind1Row116,n41SharedS10A6L5StarR127J101T4Kind1Row117,n41SharedS10A6L5StarR127J101T4Kind1Row118,n41SharedS10A6L5StarR127J101T4Kind1Row119,n41SharedS10A6L5StarR127J101T4Kind1Row120,n41SharedS10A6L5StarR127J101T4Kind1Row121,n41SharedS10A6L5StarR127J101T4Kind1Row124,n41SharedS10A6L5StarR127J101T4Kind1Row127,n41SharedS10A6L5StarR127J101T4Kind1Row128,n41SharedS10A6L5StarR127J101T4Kind1Row129,n41SharedS10A6L5StarR127J101T4Kind1Row130,n41SharedS10A6L5StarR127J101T4Kind1Row131]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk4_eq : n41SharedS10A6L5StarR127J101T4Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [116, 117, 118, 119, 120, 121, 124, 127, 128, 129, 130, 131] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind1Chunk4, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind1Chunk4_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind1Row116_sub : n41SharedS10A6L5StarR127J101T4Kind1Row116 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row116_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row117_sub : n41SharedS10A6L5StarR127J101T4Kind1Row117 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row117_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row118_sub : n41SharedS10A6L5StarR127J101T4Kind1Row118 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row118_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row119_sub : n41SharedS10A6L5StarR127J101T4Kind1Row119 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row119_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row120_sub : n41SharedS10A6L5StarR127J101T4Kind1Row120 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row120_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row121_sub : n41SharedS10A6L5StarR127J101T4Kind1Row121 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row121_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row124_sub : n41SharedS10A6L5StarR127J101T4Kind1Row124 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row124_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row127_sub : n41SharedS10A6L5StarR127J101T4Kind1Row127 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row127_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row128_sub : n41SharedS10A6L5StarR127J101T4Kind1Row128 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row128_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row129_sub : n41SharedS10A6L5StarR127J101T4Kind1Row129 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row129_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row130_sub : n41SharedS10A6L5StarR127J101T4Kind1Row130 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row130_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row131_sub : n41SharedS10A6L5StarR127J101T4Kind1Row131 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row131_sub
end ProofLab.Erdos1011N41
