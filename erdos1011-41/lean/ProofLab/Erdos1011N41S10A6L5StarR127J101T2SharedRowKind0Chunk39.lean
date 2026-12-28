import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row993 : Erdos1011Row := ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row994 : Erdos1011Row := ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row995 : Erdos1011Row := ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1000 : Erdos1011Row := ⟨[(57, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1001 : Erdos1011Row := ⟨[(58, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1002 : Erdos1011Row := ⟨[(67, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1003 : Erdos1011Row := ⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1008 : Erdos1011Row := ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1009 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1011 : Erdos1011Row := ⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1012 : Erdos1011Row := ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1013 : Erdos1011Row := ⟨[(67, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk39 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row993,n41SharedS10A6L5StarR127J101T2Kind0Row994,n41SharedS10A6L5StarR127J101T2Kind0Row995,n41SharedS10A6L5StarR127J101T2Kind0Row1000,n41SharedS10A6L5StarR127J101T2Kind0Row1001,n41SharedS10A6L5StarR127J101T2Kind0Row1002,n41SharedS10A6L5StarR127J101T2Kind0Row1003,n41SharedS10A6L5StarR127J101T2Kind0Row1008,n41SharedS10A6L5StarR127J101T2Kind0Row1009,n41SharedS10A6L5StarR127J101T2Kind0Row1011,n41SharedS10A6L5StarR127J101T2Kind0Row1012,n41SharedS10A6L5StarR127J101T2Kind0Row1013]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk39_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk39 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [993, 994, 995, 1000, 1001, 1002, 1003, 1008, 1009, 1011, 1012, 1013] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk39, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk39_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row993_sub : n41SharedS10A6L5StarR127J101T2Kind0Row993 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row993_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row994_sub : n41SharedS10A6L5StarR127J101T2Kind0Row994 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row994_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row995_sub : n41SharedS10A6L5StarR127J101T2Kind0Row995 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row995_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1000_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1000 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1000_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1001_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1001 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1001_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1002_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1002 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1002_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1003_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1003 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1003_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1008_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1008 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1008_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1009_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1009 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1009_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1011_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1011 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1011_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1012_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1012 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1012_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1013_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1013 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1013_sub
end ProofLab.Erdos1011N41
