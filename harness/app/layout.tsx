import Link from "next/link";
import "./globals.css";

export const metadata = { title: "Swarm studies · Local runs" };

export default function Layout({ children }: { children: React.ReactNode }) {
  return <html lang="en"><body>
    <header><Link href="/">Swarm studies</Link> / Local harness</header>
    <main>{children}</main>
  </body></html>;
}
