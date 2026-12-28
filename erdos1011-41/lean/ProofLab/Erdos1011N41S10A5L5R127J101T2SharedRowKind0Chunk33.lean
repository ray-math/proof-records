import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row991 : Erdos1011Row := ⟨[(46, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row992 : Erdos1011Row := ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row993 : Erdos1011Row := ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row994 : Erdos1011Row := ⟨[(67, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row995 : Erdos1011Row := ⟨[(68, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1000 : Erdos1011Row := ⟨[(27, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1002 : Erdos1011Row := ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1003 : Erdos1011Row := ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1004 : Erdos1011Row := ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1005 : Erdos1011Row := ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1010 : Erdos1011Row := ⟨[(57, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1011 : Erdos1011Row := ⟨[(58, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row991,n41SharedS10A5L5R127J101T2Kind0Row992,n41SharedS10A5L5R127J101T2Kind0Row993,n41SharedS10A5L5R127J101T2Kind0Row994,n41SharedS10A5L5R127J101T2Kind0Row995,n41SharedS10A5L5R127J101T2Kind0Row1000,n41SharedS10A5L5R127J101T2Kind0Row1002,n41SharedS10A5L5R127J101T2Kind0Row1003,n41SharedS10A5L5R127J101T2Kind0Row1004,n41SharedS10A5L5R127J101T2Kind0Row1005,n41SharedS10A5L5R127J101T2Kind0Row1010,n41SharedS10A5L5R127J101T2Kind0Row1011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk33_eq : n41SharedS10A5L5R127J101T2Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [991, 992, 993, 994, 995, 1000, 1002, 1003, 1004, 1005, 1010, 1011] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk33, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row991_sub : n41SharedS10A5L5R127J101T2Kind0Row991 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row991_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row992_sub : n41SharedS10A5L5R127J101T2Kind0Row992 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row992_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row993_sub : n41SharedS10A5L5R127J101T2Kind0Row993 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row993_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row994_sub : n41SharedS10A5L5R127J101T2Kind0Row994 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row994_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row995_sub : n41SharedS10A5L5R127J101T2Kind0Row995 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row995_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1000_sub : n41SharedS10A5L5R127J101T2Kind0Row1000 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1000_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1002_sub : n41SharedS10A5L5R127J101T2Kind0Row1002 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1002_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1003_sub : n41SharedS10A5L5R127J101T2Kind0Row1003 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1003_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1004_sub : n41SharedS10A5L5R127J101T2Kind0Row1004 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1004_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1005_sub : n41SharedS10A5L5R127J101T2Kind0Row1005 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1005_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1010_sub : n41SharedS10A5L5R127J101T2Kind0Row1010 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1010_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1011_sub : n41SharedS10A5L5R127J101T2Kind0Row1011 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1011_sub
end ProofLab.Erdos1011N41
