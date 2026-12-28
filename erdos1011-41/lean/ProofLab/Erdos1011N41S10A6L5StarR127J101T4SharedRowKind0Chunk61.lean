import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1987 : Erdos1011Row := ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1990 : Erdos1011Row := ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1991 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1994 : Erdos1011Row := ⟨[(46, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1998 : Erdos1011Row := ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2004 : Erdos1011Row := ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2009 : Erdos1011Row := ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2013 : Erdos1011Row := ⟨[(58, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2014 : Erdos1011Row := ⟨[(59, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2016 : Erdos1011Row := ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2021 : Erdos1011Row := ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2022 : Erdos1011Row := ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk61 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1987,n41SharedS10A6L5StarR127J101T4Kind0Row1990,n41SharedS10A6L5StarR127J101T4Kind0Row1991,n41SharedS10A6L5StarR127J101T4Kind0Row1994,n41SharedS10A6L5StarR127J101T4Kind0Row1998,n41SharedS10A6L5StarR127J101T4Kind0Row2004,n41SharedS10A6L5StarR127J101T4Kind0Row2009,n41SharedS10A6L5StarR127J101T4Kind0Row2013,n41SharedS10A6L5StarR127J101T4Kind0Row2014,n41SharedS10A6L5StarR127J101T4Kind0Row2016,n41SharedS10A6L5StarR127J101T4Kind0Row2021,n41SharedS10A6L5StarR127J101T4Kind0Row2022]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk61_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk61 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1987, 1990, 1991, 1994, 1998, 2004, 2009, 2013, 2014, 2016, 2021, 2022] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk61, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk61_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1987_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1987 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1987_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1990_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1990 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1990_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1991_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1991 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1991_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1994_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1994 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1994_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1998_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1998 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1998_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2004_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2004 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2004_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2009_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2009 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2009_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2013_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2013 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2013_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2014_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2014 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2014_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2016_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2016 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2016_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2021_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2021 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2021_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2022_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2022 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2022_sub
end ProofLab.Erdos1011N41
