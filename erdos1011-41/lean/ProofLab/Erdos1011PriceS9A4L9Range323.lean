import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range323Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range323Table : List Erdos1011PriceWitness := [
  ⟨323, 1, 6, 8, 28⟩,
  ⟨323, 2, 6, 6, 32⟩,
  ⟨323, 64, 8, 4, 30⟩,
  ⟨323, 65, 6, 8, 42⟩,
  ⟨323, 66, 6, 6, 44⟩,
  ⟨323, 256, 8, 6, 30⟩,
  ⟨323, 258, 6, 6, 46⟩,
  ⟨323, 320, 6, 6, 46⟩,
  ⟨323, 322, 6, 8, 48⟩,
  ⟨324, 4, 6, 8, 22⟩,
  ⟨324, 64, 8, 6, 22⟩,
  ⟨324, 68, 6, 8, 30⟩,
  ⟨324, 256, 6, 6, 24⟩,
  ⟨324, 260, 6, 8, 28⟩,
  ⟨324, 320, 6, 8, 32⟩,
  ⟨324, 324, 0, 8, 24⟩,
  ⟨325, 1, 6, 6, 28⟩,
  ⟨325, 4, 6, 6, 28⟩,
  ⟨325, 5, 6, 8, 42⟩,
  ⟨325, 64, 6, 6, 28⟩,
  ⟨325, 65, 6, 6, 40⟩,
  ⟨325, 68, 6, 6, 40⟩,
  ⟨325, 69, 6, 8, 44⟩,
  ⟨325, 256, 6, 6, 28⟩,
  ⟨325, 260, 6, 6, 40⟩,
  ⟨325, 320, 6, 8, 42⟩,
  ⟨325, 324, 6, 8, 44⟩,
  ⟨326, 2, 6, 6, 30⟩,
  ⟨326, 4, 6, 8, 28⟩,
  ⟨326, 64, 6, 6, 30⟩,
  ⟨326, 66, 6, 6, 42⟩,
  ⟨326, 68, 6, 8, 42⟩,
  ⟨326, 256, 6, 4, 30⟩,
  ⟨326, 258, 6, 6, 44⟩,
  ⟨326, 260, 6, 6, 42⟩,
  ⟨326, 320, 6, 6, 42⟩,
  ⟨326, 322, 6, 8, 46⟩,
  ⟨326, 324, 6, 8, 44⟩,
  ⟨327, 1, 6, 6, 34⟩,
  ⟨327, 2, 6, 6, 34⟩,
  ⟨327, 4, 6, 6, 34⟩,
  ⟨327, 5, 4, 8, 54⟩,
  ⟨327, 64, 6, 4, 32⟩,
  ⟨327, 65, 6, 6, 52⟩,
  ⟨327, 66, 6, 6, 52⟩,
  ⟨327, 68, 6, 6, 52⟩,
  ⟨327, 69, 4, 8, 62⟩,
  ⟨327, 256, 6, 4, 34⟩,
  ⟨327, 258, 6, 6, 54⟩,
  ⟨327, 260, 6, 6, 52⟩,
  ⟨327, 320, 6, 6, 52⟩,
  ⟨327, 322, 6, 8, 62⟩,
  ⟨327, 324, 6, 6, 60⟩,
  ⟨328, 8, 6, 8, 22⟩,
  ⟨328, 64, 6, 6, 24⟩,
  ⟨328, 72, 6, 8, 28⟩,
  ⟨328, 256, 8, 6, 22⟩,
  ⟨328, 264, 6, 8, 30⟩,
  ⟨328, 320, 6, 8, 32⟩,
  ⟨328, 328, 0, 8, 24⟩,
  ⟨329, 1, 6, 8, 28⟩,
  ⟨329, 8, 6, 6, 30⟩,
  ⟨329, 9, 6, 8, 40⟩,
  ⟨329, 64, 6, 6, 30⟩,
  ⟨329, 65, 6, 8, 42⟩,
  ⟨329, 72, 6, 6, 42⟩,
  ⟨329, 73, 6, 8, 42⟩,
  ⟨329, 256, 6, 6, 30⟩,
  ⟨329, 264, 6, 6, 44⟩,
  ⟨329, 320, 6, 6, 46⟩,
  ⟨329, 328, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range323Keys : erdos1011PriceS9A4L9Range323Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range323Domain 323 7 := by decide +kernel

theorem erdos1011PriceS9A4L9Range323Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range323Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range323 {R J : Nat}
    (hR : 323 ≤ R ∧ R < 330) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range323Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range323Keys erdos1011PriceS9A4L9Range323Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range323
