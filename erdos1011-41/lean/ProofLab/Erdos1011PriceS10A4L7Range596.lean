import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range596Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range596Table : List Erdos1011PriceWitness := [
  ⟨596, 4, 8, 8, 32⟩,
  ⟨596, 16, 8, 8, 32⟩,
  ⟨596, 20, 8, 8, 48⟩,
  ⟨596, 64, 8, 8, 32⟩,
  ⟨596, 68, 8, 8, 48⟩,
  ⟨596, 80, 8, 8, 48⟩,
  ⟨596, 84, 8, 8, 48⟩,
  ⟨596, 512, 8, 8, 32⟩,
  ⟨596, 516, 8, 8, 48⟩,
  ⟨596, 528, 8, 8, 48⟩,
  ⟨596, 532, 8, 8, 48⟩,
  ⟨596, 576, 8, 8, 48⟩,
  ⟨596, 580, 6, 8, 46⟩,
  ⟨596, 592, 8, 8, 48⟩,
  ⟨596, 596, 0, 8, 32⟩,
  ⟨597, 1, 8, 8, 40⟩,
  ⟨597, 4, 8, 6, 40⟩,
  ⟨597, 5, 8, 8, 64⟩,
  ⟨597, 16, 8, 6, 40⟩,
  ⟨597, 17, 8, 8, 64⟩,
  ⟨597, 20, 8, 8, 64⟩,
  ⟨597, 21, 8, 8, 72⟩,
  ⟨597, 64, 8, 8, 40⟩,
  ⟨597, 68, 8, 8, 64⟩,
  ⟨597, 80, 8, 8, 64⟩,
  ⟨597, 84, 8, 8, 72⟩,
  ⟨597, 512, 8, 8, 40⟩,
  ⟨597, 513, 6, 8, 64⟩,
  ⟨597, 516, 8, 8, 64⟩,
  ⟨597, 517, 6, 8, 70⟩,
  ⟨597, 528, 8, 8, 64⟩,
  ⟨597, 529, 6, 8, 70⟩,
  ⟨597, 532, 8, 8, 72⟩,
  ⟨597, 533, 6, 8, 64⟩,
  ⟨597, 576, 6, 8, 64⟩,
  ⟨597, 580, 6, 8, 70⟩,
  ⟨597, 592, 6, 8, 70⟩,
  ⟨597, 596, 6, 8, 64⟩,
  ⟨598, 2, 8, 8, 40⟩,
  ⟨598, 4, 8, 8, 40⟩,
  ⟨598, 16, 8, 6, 40⟩,
  ⟨598, 18, 8, 8, 64⟩,
  ⟨598, 20, 8, 8, 64⟩,
  ⟨598, 64, 8, 6, 40⟩,
  ⟨598, 66, 8, 8, 64⟩,
  ⟨598, 68, 8, 8, 64⟩,
  ⟨598, 80, 8, 8, 64⟩,
  ⟨598, 82, 8, 8, 72⟩,
  ⟨598, 84, 8, 8, 72⟩,
  ⟨598, 512, 8, 8, 40⟩,
  ⟨598, 514, 6, 8, 64⟩,
  ⟨598, 516, 6, 8, 64⟩,
  ⟨598, 528, 8, 8, 64⟩,
  ⟨598, 530, 6, 8, 70⟩,
  ⟨598, 532, 6, 8, 70⟩,
  ⟨598, 576, 8, 8, 64⟩,
  ⟨598, 578, 6, 8, 70⟩,
  ⟨598, 580, 6, 8, 70⟩,
  ⟨598, 592, 8, 8, 72⟩,
  ⟨598, 594, 6, 8, 64⟩,
  ⟨598, 596, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range596Keys : erdos1011PriceS10A4L7Range596Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range596Domain 596 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range596Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range596Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range596 {R J : Nat}
    (hR : 596 ≤ R ∧ R < 599) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range596Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range596Keys erdos1011PriceS10A4L7Range596Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range596
