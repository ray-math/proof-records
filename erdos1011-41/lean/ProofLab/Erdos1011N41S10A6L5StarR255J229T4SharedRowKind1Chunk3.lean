import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind1Row72 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row73 : Erdos1011Row := ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row74 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row75 : Erdos1011Row := ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row76 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row77 : Erdos1011Row := ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row80 : Erdos1011Row := ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row83 : Erdos1011Row := ⟨[(1612, (1 : Int)), (588, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row84 : Erdos1011Row := ⟨[(1613, (1 : Int)), (589, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row85 : Erdos1011Row := ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row86 : Erdos1011Row := ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row87 : Erdos1011Row := ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind1Chunk3 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind1Row72,n41SharedS10A6L5StarR255J229T4Kind1Row73,n41SharedS10A6L5StarR255J229T4Kind1Row74,n41SharedS10A6L5StarR255J229T4Kind1Row75,n41SharedS10A6L5StarR255J229T4Kind1Row76,n41SharedS10A6L5StarR255J229T4Kind1Row77,n41SharedS10A6L5StarR255J229T4Kind1Row80,n41SharedS10A6L5StarR255J229T4Kind1Row83,n41SharedS10A6L5StarR255J229T4Kind1Row84,n41SharedS10A6L5StarR255J229T4Kind1Row85,n41SharedS10A6L5StarR255J229T4Kind1Row86,n41SharedS10A6L5StarR255J229T4Kind1Row87]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk3_eq : n41SharedS10A6L5StarR255J229T4Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 5 255 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [72, 73, 74, 75, 76, 77, 80, 83, 84, 85, 86, 87] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind1Chunk3, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind1Chunk3_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind1Row72_sub : n41SharedS10A6L5StarR255J229T4Kind1Row72 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row72_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row73_sub : n41SharedS10A6L5StarR255J229T4Kind1Row73 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row73_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row74_sub : n41SharedS10A6L5StarR255J229T4Kind1Row74 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row74_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row75_sub : n41SharedS10A6L5StarR255J229T4Kind1Row75 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row75_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row76_sub : n41SharedS10A6L5StarR255J229T4Kind1Row76 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row76_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row77_sub : n41SharedS10A6L5StarR255J229T4Kind1Row77 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row77_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row80_sub : n41SharedS10A6L5StarR255J229T4Kind1Row80 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row80_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row83_sub : n41SharedS10A6L5StarR255J229T4Kind1Row83 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row83_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row84_sub : n41SharedS10A6L5StarR255J229T4Kind1Row84 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row84_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row85_sub : n41SharedS10A6L5StarR255J229T4Kind1Row85 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row85_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row86_sub : n41SharedS10A6L5StarR255J229T4Kind1Row86 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row86_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row87_sub : n41SharedS10A6L5StarR255J229T4Kind1Row87 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row87_sub
end ProofLab.Erdos1011N41
