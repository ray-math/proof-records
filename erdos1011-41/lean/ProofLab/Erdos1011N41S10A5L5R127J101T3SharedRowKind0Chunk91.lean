import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row2005 : Erdos1011Row := ⟨[(89, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2008 : Erdos1011Row := ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2009 : Erdos1011Row := ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2010 : Erdos1011Row := ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2011 : Erdos1011Row := ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2012 : Erdos1011Row := ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2013 : Erdos1011Row := ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2018 : Erdos1011Row := ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2019 : Erdos1011Row := ⟨[(58, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2020 : Erdos1011Row := ⟨[(59, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2021 : Erdos1011Row := ⟨[(78, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2022 : Erdos1011Row := ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk91 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row2005,n41SharedS10A5L5R127J101T3Kind0Row2008,n41SharedS10A5L5R127J101T3Kind0Row2009,n41SharedS10A5L5R127J101T3Kind0Row2010,n41SharedS10A5L5R127J101T3Kind0Row2011,n41SharedS10A5L5R127J101T3Kind0Row2012,n41SharedS10A5L5R127J101T3Kind0Row2013,n41SharedS10A5L5R127J101T3Kind0Row2018,n41SharedS10A5L5R127J101T3Kind0Row2019,n41SharedS10A5L5R127J101T3Kind0Row2020,n41SharedS10A5L5R127J101T3Kind0Row2021,n41SharedS10A5L5R127J101T3Kind0Row2022]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk91_eq : n41SharedS10A5L5R127J101T3Kind0Chunk91 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [2005, 2008, 2009, 2010, 2011, 2012, 2013, 2018, 2019, 2020, 2021, 2022] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk91_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk91, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk91_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row2005_sub : n41SharedS10A5L5R127J101T3Kind0Row2005 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2005_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2008_sub : n41SharedS10A5L5R127J101T3Kind0Row2008 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2008_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2009_sub : n41SharedS10A5L5R127J101T3Kind0Row2009 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2009_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2010_sub : n41SharedS10A5L5R127J101T3Kind0Row2010 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2010_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2011_sub : n41SharedS10A5L5R127J101T3Kind0Row2011 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2011_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2012_sub : n41SharedS10A5L5R127J101T3Kind0Row2012 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2012_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2013_sub : n41SharedS10A5L5R127J101T3Kind0Row2013 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2013_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2018_sub : n41SharedS10A5L5R127J101T3Kind0Row2018 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2018_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2019_sub : n41SharedS10A5L5R127J101T3Kind0Row2019 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2019_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2020_sub : n41SharedS10A5L5R127J101T3Kind0Row2020 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2020_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2021_sub : n41SharedS10A5L5R127J101T3Kind0Row2021 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2021_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2022_sub : n41SharedS10A5L5R127J101T3Kind0Row2022 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2022_sub
end ProofLab.Erdos1011N41
