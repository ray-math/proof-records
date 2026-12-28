import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row1782 : Erdos1011Row := ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1784 : Erdos1011Row := ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1788 : Erdos1011Row := ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1789 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1790 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1792 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1793 : Erdos1011Row := ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1798 : Erdos1011Row := ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1800 : Erdos1011Row := ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1801 : Erdos1011Row := ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1802 : Erdos1011Row := ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1803 : Erdos1011Row := ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk48 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row1782,n41SharedS10A6L5StarR509J229T3Kind0Row1784,n41SharedS10A6L5StarR509J229T3Kind0Row1788,n41SharedS10A6L5StarR509J229T3Kind0Row1789,n41SharedS10A6L5StarR509J229T3Kind0Row1790,n41SharedS10A6L5StarR509J229T3Kind0Row1792,n41SharedS10A6L5StarR509J229T3Kind0Row1793,n41SharedS10A6L5StarR509J229T3Kind0Row1798,n41SharedS10A6L5StarR509J229T3Kind0Row1800,n41SharedS10A6L5StarR509J229T3Kind0Row1801,n41SharedS10A6L5StarR509J229T3Kind0Row1802,n41SharedS10A6L5StarR509J229T3Kind0Row1803]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk48_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [1782, 1784, 1788, 1789, 1790, 1792, 1793, 1798, 1800, 1801, 1802, 1803] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk48, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk48_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1782_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1782 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1782_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1784_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1784 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1784_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1788_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1788 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1788_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1789_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1789 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1789_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1790_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1790 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1790_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1792_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1792 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1792_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1793_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1793 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1793_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1798_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1798 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1798_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1800_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1800 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1800_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1801_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1801 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1801_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1802_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1802 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1802_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1803_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1803 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1803_sub
end ProofLab.Erdos1011N41
