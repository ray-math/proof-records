import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1014 : Erdos1011Row := ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1017 : Erdos1011Row := ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1018 : Erdos1011Row := ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1022 : Erdos1011Row := ⟨[(57, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1023 : Erdos1011Row := ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1024 : Erdos1011Row := ⟨[(67, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1030 : Erdos1011Row := ⟨[(27, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1031 : Erdos1011Row := ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1033 : Erdos1011Row := ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1034 : Erdos1011Row := ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1035 : Erdos1011Row := ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1036 : Erdos1011Row := ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk40 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1014,n41SharedS10A6L5StarR127J101T2Kind0Row1017,n41SharedS10A6L5StarR127J101T2Kind0Row1018,n41SharedS10A6L5StarR127J101T2Kind0Row1022,n41SharedS10A6L5StarR127J101T2Kind0Row1023,n41SharedS10A6L5StarR127J101T2Kind0Row1024,n41SharedS10A6L5StarR127J101T2Kind0Row1030,n41SharedS10A6L5StarR127J101T2Kind0Row1031,n41SharedS10A6L5StarR127J101T2Kind0Row1033,n41SharedS10A6L5StarR127J101T2Kind0Row1034,n41SharedS10A6L5StarR127J101T2Kind0Row1035,n41SharedS10A6L5StarR127J101T2Kind0Row1036]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk40_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1014, 1017, 1018, 1022, 1023, 1024, 1030, 1031, 1033, 1034, 1035, 1036] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk40, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk40_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1014_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1014 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1014_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1017_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1017 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1017_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1018_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1018 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1018_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1022_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1022 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1022_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1023_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1023 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1023_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1024_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1024 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1024_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1030_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1030 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1030_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1031_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1031 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1031_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1033_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1033 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1033_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1034_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1034 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1034_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1035_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1035 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1035_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1036_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1036 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1036_sub
end ProofLab.Erdos1011N41
