import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1998 : Erdos1011Row := ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2003 : Erdos1011Row := ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2004 : Erdos1011Row := ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2005 : Erdos1011Row := ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2008 : Erdos1011Row := ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2009 : Erdos1011Row := ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2021 : Erdos1011Row := ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2022 : Erdos1011Row := ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2024 : Erdos1011Row := ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2025 : Erdos1011Row := ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2026 : Erdos1011Row := ⟨[(68, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2027 : Erdos1011Row := ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk60 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1998,n41SharedS10A6L5StarR255J229T4Kind0Row2003,n41SharedS10A6L5StarR255J229T4Kind0Row2004,n41SharedS10A6L5StarR255J229T4Kind0Row2005,n41SharedS10A6L5StarR255J229T4Kind0Row2008,n41SharedS10A6L5StarR255J229T4Kind0Row2009,n41SharedS10A6L5StarR255J229T4Kind0Row2021,n41SharedS10A6L5StarR255J229T4Kind0Row2022,n41SharedS10A6L5StarR255J229T4Kind0Row2024,n41SharedS10A6L5StarR255J229T4Kind0Row2025,n41SharedS10A6L5StarR255J229T4Kind0Row2026,n41SharedS10A6L5StarR255J229T4Kind0Row2027]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk60_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk60 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1998, 2003, 2004, 2005, 2008, 2009, 2021, 2022, 2024, 2025, 2026, 2027] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk60, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk60_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1998_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1998 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1998_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2003_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2003 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2003_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2004_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2004 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2004_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2005_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2005 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2005_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2008_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2008 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2008_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2009_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2009 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2009_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2021_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2021 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2021_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2022_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2022 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2022_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2024_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2024 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2024_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2025_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2025 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2025_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2026_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2026 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2026_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2027_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2027 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2027_sub
end ProofLab.Erdos1011N41
