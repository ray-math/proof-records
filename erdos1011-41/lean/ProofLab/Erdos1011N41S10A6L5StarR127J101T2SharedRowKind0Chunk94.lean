import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2007 : Erdos1011Row := ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2009 : Erdos1011Row := ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2013 : Erdos1011Row := ⟨[(58, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2014 : Erdos1011Row := ⟨[(59, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2015 : Erdos1011Row := ⟨[(68, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2016 : Erdos1011Row := ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2018 : Erdos1011Row := ⟨[(965, (1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2021 : Erdos1011Row := ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2022 : Erdos1011Row := ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2024 : Erdos1011Row := ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2025 : Erdos1011Row := ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2026 : Erdos1011Row := ⟨[(68, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk94 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2007,n41SharedS10A6L5StarR127J101T2Kind0Row2009,n41SharedS10A6L5StarR127J101T2Kind0Row2013,n41SharedS10A6L5StarR127J101T2Kind0Row2014,n41SharedS10A6L5StarR127J101T2Kind0Row2015,n41SharedS10A6L5StarR127J101T2Kind0Row2016,n41SharedS10A6L5StarR127J101T2Kind0Row2018,n41SharedS10A6L5StarR127J101T2Kind0Row2021,n41SharedS10A6L5StarR127J101T2Kind0Row2022,n41SharedS10A6L5StarR127J101T2Kind0Row2024,n41SharedS10A6L5StarR127J101T2Kind0Row2025,n41SharedS10A6L5StarR127J101T2Kind0Row2026]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk94_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk94 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2007, 2009, 2013, 2014, 2015, 2016, 2018, 2021, 2022, 2024, 2025, 2026] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk94, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk94_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2007_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2007 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2007_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2009_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2009 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2009_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2013_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2013 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2013_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2014_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2014 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2014_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2015_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2015 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2015_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2016_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2016 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2016_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2018_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2018 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2018_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2021_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2021 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2021_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2022_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2022 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2022_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2024_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2024 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2024_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2025_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2025 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2025_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2026_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2026 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2026_sub
end ProofLab.Erdos1011N41
