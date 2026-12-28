import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1970 : Erdos1011Row := ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1977 : Erdos1011Row := ⟨[(1006, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1978 : Erdos1011Row := ⟨[(13, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1979 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1980 : Erdos1011Row := ⟨[(18, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1981 : Erdos1011Row := ⟨[(19, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1982 : Erdos1011Row := ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1983 : Erdos1011Row := ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1984 : Erdos1011Row := ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1985 : Erdos1011Row := ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1986 : Erdos1011Row := ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1987 : Erdos1011Row := ⟨[(89, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk86 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1970,n41SharedS10A5L5R127J101T4Kind0Row1977,n41SharedS10A5L5R127J101T4Kind0Row1978,n41SharedS10A5L5R127J101T4Kind0Row1979,n41SharedS10A5L5R127J101T4Kind0Row1980,n41SharedS10A5L5R127J101T4Kind0Row1981,n41SharedS10A5L5R127J101T4Kind0Row1982,n41SharedS10A5L5R127J101T4Kind0Row1983,n41SharedS10A5L5R127J101T4Kind0Row1984,n41SharedS10A5L5R127J101T4Kind0Row1985,n41SharedS10A5L5R127J101T4Kind0Row1986,n41SharedS10A5L5R127J101T4Kind0Row1987]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk86_eq : n41SharedS10A5L5R127J101T4Kind0Chunk86 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1970, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk86_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk86, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk86_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1970_sub : n41SharedS10A5L5R127J101T4Kind0Row1970 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1970_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1977_sub : n41SharedS10A5L5R127J101T4Kind0Row1977 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1977_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1978_sub : n41SharedS10A5L5R127J101T4Kind0Row1978 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1978_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1979_sub : n41SharedS10A5L5R127J101T4Kind0Row1979 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1979_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1980_sub : n41SharedS10A5L5R127J101T4Kind0Row1980 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1980_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1981_sub : n41SharedS10A5L5R127J101T4Kind0Row1981 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1981_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1982_sub : n41SharedS10A5L5R127J101T4Kind0Row1982 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1982_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1983_sub : n41SharedS10A5L5R127J101T4Kind0Row1983 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1983_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1984_sub : n41SharedS10A5L5R127J101T4Kind0Row1984 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1984_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1985_sub : n41SharedS10A5L5R127J101T4Kind0Row1985 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1985_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1986_sub : n41SharedS10A5L5R127J101T4Kind0Row1986 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1986_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1987_sub : n41SharedS10A5L5R127J101T4Kind0Row1987 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1987_sub
end ProofLab.Erdos1011N41
