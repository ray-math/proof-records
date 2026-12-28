import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind1Row31 : Erdos1011Row := ⟨[(1460, (1 : Int)), (436, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row32 : Erdos1011Row := ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row33 : Erdos1011Row := ⟨[(1464, (1 : Int)), (440, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row36 : Erdos1011Row := ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row39 : Erdos1011Row := ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row40 : Erdos1011Row := ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row41 : Erdos1011Row := ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row42 : Erdos1011Row := ⟨[(1492, (1 : Int)), (468, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row43 : Erdos1011Row := ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row44 : Erdos1011Row := ⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row50 : Erdos1011Row := ⟨[(1516, (1 : Int)), (492, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind1Row51 : Erdos1011Row := ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind1Chunk1 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind1Row31,n41SharedS10A6L5StarR255J229T4Kind1Row32,n41SharedS10A6L5StarR255J229T4Kind1Row33,n41SharedS10A6L5StarR255J229T4Kind1Row36,n41SharedS10A6L5StarR255J229T4Kind1Row39,n41SharedS10A6L5StarR255J229T4Kind1Row40,n41SharedS10A6L5StarR255J229T4Kind1Row41,n41SharedS10A6L5StarR255J229T4Kind1Row42,n41SharedS10A6L5StarR255J229T4Kind1Row43,n41SharedS10A6L5StarR255J229T4Kind1Row44,n41SharedS10A6L5StarR255J229T4Kind1Row50,n41SharedS10A6L5StarR255J229T4Kind1Row51]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk1_eq : n41SharedS10A6L5StarR255J229T4Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 255 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [31, 32, 33, 36, 39, 40, 41, 42, 43, 44, 50, 51] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind1Chunk1, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind1Chunk1_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind1Row31_sub : n41SharedS10A6L5StarR255J229T4Kind1Row31 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row31_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row32_sub : n41SharedS10A6L5StarR255J229T4Kind1Row32 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row32_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row33_sub : n41SharedS10A6L5StarR255J229T4Kind1Row33 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row33_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row36_sub : n41SharedS10A6L5StarR255J229T4Kind1Row36 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row36_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row39_sub : n41SharedS10A6L5StarR255J229T4Kind1Row39 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row39_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row40_sub : n41SharedS10A6L5StarR255J229T4Kind1Row40 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row40_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row41_sub : n41SharedS10A6L5StarR255J229T4Kind1Row41 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row41_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row42_sub : n41SharedS10A6L5StarR255J229T4Kind1Row42 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row42_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row43_sub : n41SharedS10A6L5StarR255J229T4Kind1Row43 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row43_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row44_sub : n41SharedS10A6L5StarR255J229T4Kind1Row44 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row44_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row50_sub : n41SharedS10A6L5StarR255J229T4Kind1Row50 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row50_sub
theorem n41SharedS10A6L5StarR255J229T4Kind1Row51_sub : n41SharedS10A6L5StarR255J229T4Kind1Row51 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind1Row51_sub
end ProofLab.Erdos1011N41
