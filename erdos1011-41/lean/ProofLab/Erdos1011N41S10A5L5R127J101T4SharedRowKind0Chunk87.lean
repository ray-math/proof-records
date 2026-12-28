import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1988 : Erdos1011Row := ⟨[(1012, (1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1989 : Erdos1011Row := ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1990 : Erdos1011Row := ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1991 : Erdos1011Row := ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1992 : Erdos1011Row := ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1993 : Erdos1011Row := ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1994 : Erdos1011Row := ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1995 : Erdos1011Row := ⟨[(1014, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1996 : Erdos1011Row := ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1997 : Erdos1011Row := ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1998 : Erdos1011Row := ⟨[(18, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1999 : Erdos1011Row := ⟨[(19, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk87 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1988,n41SharedS10A5L5R127J101T4Kind0Row1989,n41SharedS10A5L5R127J101T4Kind0Row1990,n41SharedS10A5L5R127J101T4Kind0Row1991,n41SharedS10A5L5R127J101T4Kind0Row1992,n41SharedS10A5L5R127J101T4Kind0Row1993,n41SharedS10A5L5R127J101T4Kind0Row1994,n41SharedS10A5L5R127J101T4Kind0Row1995,n41SharedS10A5L5R127J101T4Kind0Row1996,n41SharedS10A5L5R127J101T4Kind0Row1997,n41SharedS10A5L5R127J101T4Kind0Row1998,n41SharedS10A5L5R127J101T4Kind0Row1999]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk87_eq : n41SharedS10A5L5R127J101T4Kind0Chunk87 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995, 1996, 1997, 1998, 1999] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk87_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk87, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk87_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1988_sub : n41SharedS10A5L5R127J101T4Kind0Row1988 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1988_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1989_sub : n41SharedS10A5L5R127J101T4Kind0Row1989 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1989_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1990_sub : n41SharedS10A5L5R127J101T4Kind0Row1990 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1990_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1991_sub : n41SharedS10A5L5R127J101T4Kind0Row1991 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1991_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1992_sub : n41SharedS10A5L5R127J101T4Kind0Row1992 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1992_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1993_sub : n41SharedS10A5L5R127J101T4Kind0Row1993 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1993_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1994_sub : n41SharedS10A5L5R127J101T4Kind0Row1994 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1994_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1995_sub : n41SharedS10A5L5R127J101T4Kind0Row1995 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1995_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1996_sub : n41SharedS10A5L5R127J101T4Kind0Row1996 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1996_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1997_sub : n41SharedS10A5L5R127J101T4Kind0Row1997 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1997_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1998_sub : n41SharedS10A5L5R127J101T4Kind0Row1998 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1998_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1999_sub : n41SharedS10A5L5R127J101T4Kind0Row1999 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1999_sub
end ProofLab.Erdos1011N41
