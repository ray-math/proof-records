import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1866 : Erdos1011Row := ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1871 : Erdos1011Row := ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1872 : Erdos1011Row := ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1874 : Erdos1011Row := ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1875 : Erdos1011Row := ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1876 : Erdos1011Row := ⟨[(68, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1877 : Erdos1011Row := ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1878 : Erdos1011Row := ⟨[(89, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1880 : Erdos1011Row := ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1881 : Erdos1011Row := ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1885 : Erdos1011Row := ⟨[(58, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1886 : Erdos1011Row := ⟨[(59, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk52 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1866,n41SharedS10A5L5R253J101T4Kind0Row1871,n41SharedS10A5L5R253J101T4Kind0Row1872,n41SharedS10A5L5R253J101T4Kind0Row1874,n41SharedS10A5L5R253J101T4Kind0Row1875,n41SharedS10A5L5R253J101T4Kind0Row1876,n41SharedS10A5L5R253J101T4Kind0Row1877,n41SharedS10A5L5R253J101T4Kind0Row1878,n41SharedS10A5L5R253J101T4Kind0Row1880,n41SharedS10A5L5R253J101T4Kind0Row1881,n41SharedS10A5L5R253J101T4Kind0Row1885,n41SharedS10A5L5R253J101T4Kind0Row1886]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk52_eq : n41SharedS10A5L5R253J101T4Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1866, 1871, 1872, 1874, 1875, 1876, 1877, 1878, 1880, 1881, 1885, 1886] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk52_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk52, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk52_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1866_sub : n41SharedS10A5L5R253J101T4Kind0Row1866 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1866_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1871_sub : n41SharedS10A5L5R253J101T4Kind0Row1871 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1871_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1872_sub : n41SharedS10A5L5R253J101T4Kind0Row1872 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1872_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1874_sub : n41SharedS10A5L5R253J101T4Kind0Row1874 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1874_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1875_sub : n41SharedS10A5L5R253J101T4Kind0Row1875 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1875_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1876_sub : n41SharedS10A5L5R253J101T4Kind0Row1876 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1876_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1877_sub : n41SharedS10A5L5R253J101T4Kind0Row1877 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1877_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1878_sub : n41SharedS10A5L5R253J101T4Kind0Row1878 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1878_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1880_sub : n41SharedS10A5L5R253J101T4Kind0Row1880 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1880_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1881_sub : n41SharedS10A5L5R253J101T4Kind0Row1881 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1881_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1885_sub : n41SharedS10A5L5R253J101T4Kind0Row1885 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1885_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1886_sub : n41SharedS10A5L5R253J101T4Kind0Row1886 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1886_sub
end ProofLab.Erdos1011N41
